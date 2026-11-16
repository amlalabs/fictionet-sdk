import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"

package coreProofs where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

@[default_target] lean_lib FictionetCore

@[default_target] lean_lib Table

@[default_target] lean_lib Queue

@[default_target] lean_lib Machine

@[default_target] lean_lib Settle

@[default_target] lean_lib ExampleSpec

@[default_target] lean_lib Example

