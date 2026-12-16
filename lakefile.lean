import Lake
open Lake DSL
package CoeternalCharter
require Legislation from git "https://github.com/Coeternal-LLC/law-dsl.git" @ "cb7686546dcde39aa4b706ccc725590ccd9b8901"
require verso from git "https://github.com/leanprover/verso.git" @ "v4.36.0"
@[default_target] lean_lib Charter where
  globs := #[.andSubmodules `Charter]
@[default_target] lean_exe charter where
  root := `Charter.Main
