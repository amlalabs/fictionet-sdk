import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require httpSemanticsSpec from "../../../../specs/http-semantics"

package http1Spec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib Http1ProtoSpec

@[default_target] lean_lib Http1PrefixExamples

@[default_target] lean_lib Http1ReportExamples

@[default_target] lean_lib Http1ReportClosure

@[default_target] lean_lib Http1StoppedExamples

@[default_target] lean_lib Http1Shared

@[default_target] lean_lib Http1Reference

@[default_target] lean_lib Http1ContentCuts
