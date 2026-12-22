// extension.js -- Lightweight VS Code client for the native Wombat4 LSP (`build/wombat_c lsp`)
// Falls back to `src/wlsp.py` if `build/wombat_c` has not yet been built.
"use strict";

const fs = require("fs");
const path = require("path");
const vscode = require("vscode");
const { LanguageClient, TransportKind } = require("vscode-languageclient/node");

let client = null;

function resolveNativeServer(context) {
  const cfg = vscode.workspace.getConfiguration("wombat");
  const explicit = (cfg.get("compilerPath") || "").trim();
  const explicitWlib = (cfg.get("wlibPath") || "").trim();
  const findWlib = (baseDir) => {
    if (explicitWlib && fs.existsSync(explicitWlib)) return explicitWlib;
    const cand = path.join(baseDir, "wlib");
    return fs.existsSync(cand) ? cand : "wlib";
  };

  if (explicit && fs.existsSync(explicit)) {
    const baseDir = path.resolve(path.dirname(explicit), "..");
    return { command: explicit, args: ["lsp", findWlib(baseDir)] };
  }

  const folders = vscode.workspace.workspaceFolders || [];
  for (const folder of folders) {
    const root = folder.uri.fsPath;
    const bin = path.join(root, "build", "wombat_c");
    if (fs.existsSync(bin)) {
      return { command: bin, args: ["lsp", findWlib(root)] };
    }
  }

  const repoRoot = path.resolve(context.extensionPath, "..", "..");
  const bundledBin = path.join(repoRoot, "build", "wombat_c");
  if (fs.existsSync(bundledBin)) {
    return { command: bundledBin, args: ["lsp", findWlib(repoRoot)] };
  }
  return null;
}

function resolveLegacyPythonServer(context) {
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
  let serverOptions = null;

  const nativeSrv = resolveNativeServer(context);
  if (nativeSrv) {
    serverOptions = {
      command: nativeSrv.command,
      args: nativeSrv.args,
      transport: TransportKind.stdio,
    };
  } else {
    const pythonPath = cfg.get("pythonPath") || "python3";
    const serverPath = resolveLegacyPythonServer(context);
    if (!serverPath) {
      vscode.window.showWarningMessage(
        "Wombat4 LSP: could not locate build/wombat_c (run 'make bootstrap') or src/wlsp.py. Set 'wombat.compilerPath' in VS Code settings."
      );
      return;
    }
    serverOptions = {
      command: pythonPath,
      args: [serverPath],
      transport: TransportKind.stdio,
    };
  }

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
