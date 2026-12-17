#include "cli/portable.hpp"

#include <stdexcept>
#ifdef _WIN32
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#else
#include <cerrno>
#include <fcntl.h>
#include <sys/wait.h>
#include <unistd.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif
#endif

namespace portable {
namespace fs = std::filesystem;

fs::path executablePath() {
#ifdef _WIN32
    std::wstring name(32768, L'\0');
    auto size = GetModuleFileNameW(nullptr, name.data(), static_cast<DWORD>(name.size()));
    if (!size || size >= name.size()) throw std::runtime_error("Cannot locate executable");
    name.resize(size);
    return fs::canonical(name);
#elif defined(__APPLE__)
    std::uint32_t size = 0;
    _NSGetExecutablePath(nullptr, &size);
    std::string name(size, '\0');
    if (_NSGetExecutablePath(name.data(), &size)) throw std::runtime_error("Cannot locate executable");
    return fs::canonical(name.c_str());
#else
    return fs::canonical("/proc/self/exe");
#endif
}

#ifdef _WIN32
// Quote for the Windows C runtime, including backslashes before quotes and
// trailing backslashes. No input is interpreted by cmd.exe or PowerShell.
static std::wstring quote(const std::wstring& argument) {
    std::wstring result = L"\"";
    std::size_t slashes = 0;
    for (auto c : argument) {
        if (c == L'\\') {
            ++slashes;
            continue;
        }
        result.append(c == L'"' ? 2 * slashes + 1 : slashes, L'\\');
        slashes = 0;
        result += c;
    }
    result.append(2 * slashes, L'\\');
    return result + L'"';
}
#endif

int execute(const fs::path& program, const std::vector<std::string>& args,
            const fs::path& cwd, const fs::path& log) {
    if (!fs::is_regular_file(program))
        throw std::runtime_error("Missing packaged executable " + program.u8string());
#ifdef _WIN32
    auto command = quote(program.native());
    for (const auto& arg : args) command += L" " + quote(fs::u8path(arg).native());
    SECURITY_ATTRIBUTES security{sizeof(SECURITY_ATTRIBUTES), nullptr, TRUE};
    HANDLE output = CreateFileW(log.c_str(), GENERIC_WRITE, FILE_SHARE_READ, &security,
                                CREATE_NEW, FILE_ATTRIBUTE_NORMAL, nullptr);
    if (output == INVALID_HANDLE_VALUE) throw std::runtime_error("Cannot create stage log");
    STARTUPINFOW startup{};
    startup.cb = sizeof(startup);
    startup.dwFlags = STARTF_USESTDHANDLES;
    startup.hStdOutput = startup.hStdError = output;
    startup.hStdInput = CreateFileW(L"NUL", GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE,
                                   &security, OPEN_EXISTING, 0, nullptr);
    PROCESS_INFORMATION process{};
    auto ok = CreateProcessW(program.c_str(), command.data(), nullptr, nullptr, TRUE,
                             CREATE_NO_WINDOW, nullptr, cwd.c_str(), &startup, &process);
    CloseHandle(output);
    if (startup.hStdInput != INVALID_HANDLE_VALUE) CloseHandle(startup.hStdInput);
    if (!ok) throw std::runtime_error("Cannot launch " + program.u8string());
    CloseHandle(process.hThread);
    DWORD code = 2;
    if (WaitForSingleObject(process.hProcess, INFINITE) == WAIT_OBJECT_0)
        GetExitCodeProcess(process.hProcess, &code);
    CloseHandle(process.hProcess);
    return static_cast<int>(code);
#else
    std::vector<char*> argv{const_cast<char*>(program.c_str())};
    for (const auto& arg : args) argv.push_back(const_cast<char*>(arg.c_str()));
    argv.push_back(nullptr);
    auto pid = fork();
    if (pid < 0) throw std::runtime_error("Cannot start process");
    if (pid == 0) {
        int fd = open(log.c_str(), O_WRONLY | O_CREAT | O_EXCL, 0600);
        if (fd < 0 || dup2(fd, STDOUT_FILENO) < 0 || dup2(fd, STDERR_FILENO) < 0 ||
            chdir(cwd.c_str()) != 0) _exit(126);
        if (fd > STDERR_FILENO) close(fd);
        execv(program.c_str(), argv.data());
        _exit(127);
    }
    int status;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) throw std::runtime_error("Cannot wait for process");
    }
    return WIFEXITED(status) ? WEXITSTATUS(status) : 2;
#endif
}

} // namespace portable
