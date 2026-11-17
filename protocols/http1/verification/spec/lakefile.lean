import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"

package http1Spec where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

@[default_target] lean_lib Http1ProtoSpec

@[default_target] lean_lib Http1PrefixExamples

@[default_target] lean_lib Http1ReportExamples
