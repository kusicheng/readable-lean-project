'use strict';

const { execFile } = require('node:child_process');
const path = require('node:path');

function compile(compiler, action, input, project, offline) {
    if (compiler && !path.isAbsolute(compiler)) {
        throw new Error('Set an absolute compiler path or leave the setting empty to use PATH.');
    }
    const args = [action, input, '--json'];
    if (project) args.push('--project', project);
    if (offline && action === 'paper') args.push('--offline');
    return new Promise((resolve, reject) => {
        execFile(compiler || 'lean-to-latex', args, { windowsHide: true, shell: false },
            (error, stdout, stderr) => {
                if (error?.code === 'ENOENT') {
                    return reject(new Error('Install Lean to LaTeX 0.2.0 and set leanToLatex.compilerPath.'));
                }
                try {
                    const reply = JSON.parse(stdout);
                    if (reply.status === 'error') {
                        return reject(new Error(reply.error + (reply.log ? ' — see ' + reply.log : '')));
                    }
                    const partial = error?.code === 1 && reply.status === 'partial';
                    if ((!partial && (error || reply.status !== 'complete')) ||
                        !path.isAbsolute(reply.tex) || (action === 'paper' && !path.isAbsolute(reply.pdf))) {
                        throw new Error();
                    }
                    resolve(reply);
                } catch {
                    reject(new Error(stderr.trim() || 'Unexpected compiler reply. Check the installed version.'));
                }
            });
    });
}

function activate(context) {
    const vscode = require('vscode');
    for (const action of ['explain', 'paper']) {
        const command = vscode.commands.registerCommand('leanToLatex.' + action, async () => {
            const document = vscode.window.activeTextEditor?.document;
            if (!vscode.workspace.isTrusted || !document || document.uri.scheme !== 'file' ||
                !document.fileName.endsWith('.lean') || document.isDirty) {
                return vscode.window.showErrorMessage('Open a saved .lean file in a trusted workspace first.');
            }
            const settings = vscode.workspace.getConfiguration('leanToLatex', document.uri);
            const lake = settings.get('useLake');
            const root = vscode.workspace.getWorkspaceFolder(document.uri)?.uri.fsPath;
            if (lake && !root) return vscode.window.showErrorMessage('Open the Lake project folder first.');
            try {
                const reply = await vscode.window.withProgress({
                    location: vscode.ProgressLocation.Notification, title: 'Checking Lean proofs…'
                }, () => compile(settings.get('compilerPath'), action, document.fileName,
                    lake ? root : undefined, settings.get('offline')));
                if (reply.status === 'partial') {
                    vscode.window.showWarningMessage('Partial narration. Review the missing steps in ' + reply.log);
                }
                await vscode.window.showTextDocument(vscode.Uri.file(reply.tex), { preview: false });
                if (reply.pdf) await vscode.commands.executeCommand('vscode.open', vscode.Uri.file(reply.pdf));
            } catch (error) {
                vscode.window.showErrorMessage(error.message);
            }
        });
        context.subscriptions.push(command);
    }
}

module.exports = { activate, compile };
