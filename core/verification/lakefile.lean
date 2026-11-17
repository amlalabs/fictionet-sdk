import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require domainNamesSpec from "../../specs/domain-names"
require serialArithmeticSpec from "serial-spec"
require sharedRttSpec from "rtt-spec"

package coreProofs where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

@[default_target] lean_lib FictionetCore

@[default_target] lean_lib DomainNameProofs

@[default_target] lean_lib Table

@[default_target] lean_lib Queue

@[default_target] lean_lib Machine

@[default_target] lean_lib Stack

@[default_target] lean_lib ExampleSpec

@[default_target] lean_lib Example

@[default_target] lean_lib Serial

@[default_target] lean_lib SerialFacts

@[default_target] lean_lib RttProofs

@[default_target] lean_lib RttFacts

@[default_target] lean_lib RttAdapter
