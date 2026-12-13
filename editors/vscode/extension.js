// extension.js -- Lightweight VS Code client for the zero-dependency Wombat4 LSP (`src/wlsp.py`)
"use strict";

const fs = require("fs");
const path = require("path");
const vscode = require("vscode");
const { LanguageClient, TransportKind } = require("vscode-languageclient/node");

let client = null;

function resolveServerPath(context) {
  const cfg = vscode.workspace.getConfiguration("wombat");
  const explicit = (cfg.get("serverPath") || "").trim();
  if (explicit && fs.existsSync(explicit)) {
    return explicit;
  }
  const folders = vscode.workspace.workspaceFolders || [];
  for (const folder of folders) {
    const candidate = path.join(folder.uri.fsPath, "src", "wlsp.py");
    if (fs.existsSync(candidate)) {
      return candidate;
    }
  }
  const bundled = path.resolve(context.extensionPath, "..", "..", "src", "wlsp.py");
  if (fs.existsSync(bundled)) {
    return bundled;
  }
  return null;
}

function activate(context) {
  const cfg = vscode.workspace.getConfiguration("wombat");
  const pythonPath = cfg.get("pythonPath") || "python3";
  const serverPath = resolveServerPath(context);

  if (!serverPath) {
    vscode.window.showWarningMessage(
      "Wombat4 LSP: could not locate src/wlsp.py. Set 'wombat.serverPath' in VS Code settings."
    );
    return;
  }

  const serverOptions = {
    command: pythonPath,
    args: [serverPath],
    transport: TransportKind.stdio,
  };

  const clientOptions = {
    documentSelector: [{ scheme: "file", language: "wombat" }],
    synchronize: {
      configurationSection: "wombat",
    },
  };

  client = new LanguageClient(
    "wombat4-lsp",
    "Wombat4 Language Server",
    serverOptions,
    clientOptions
  );

  client.start();
  context.subscriptions.push({
    dispose: () => {
      if (client) {
        return client.stop();
      }
      return undefined;
    },
  });
}

function deactivate() {
  if (!client) {
    return undefined;
  }
  return client.stop();
}

module.exports = { activate, deactivate };
