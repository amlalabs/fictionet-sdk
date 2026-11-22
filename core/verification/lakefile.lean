import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require entropySpec from "entropy-spec"
require timersSpec from "timers-spec"
require serialArithmeticSpec from "serial-spec"
require sharedRttSpec from "rtt-spec"
require byteStreamSpec from "byte-stream-spec"
require cryptoSpec from "crypto-spec"

package coreProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib FictionetCore

@[default_target] lean_lib Table

@[default_target] lean_lib AddressOctets

@[default_target] lean_lib Endpoints

@[default_target] lean_lib QueueFacts

@[default_target] lean_lib Queue

@[default_target] lean_lib Deque

@[default_target] lean_lib Machine

@[default_target] lean_lib Stack

@[default_target] lean_lib InPlace

@[default_target] lean_lib Fork

@[default_target] lean_lib Demux

@[default_target] lean_lib Liveness

@[default_target] lean_lib LivenessRefines

@[default_target] lean_lib Entropy

@[default_target] lean_lib EntropyFacts

@[default_target] lean_lib TimersFacts

@[default_target] lean_lib Timers

@[default_target] lean_lib Serial

@[default_target] lean_lib SerialFacts

@[default_target] lean_lib RttProofs

@[default_target] lean_lib RttFacts

@[default_target] lean_lib RttAdapter

@[default_target] lean_lib CreditProofs

@[default_target] lean_lib ReceiveBufferFacts

@[default_target] lean_lib ReceiveBufferProofs

@[default_target] lean_lib OctetsProofs

@[default_target] lean_lib Answers

@[default_target] lean_lib AnswersFork

@[default_target] lean_lib Kept

@[default_target] lean_lib Pool

@[default_target] lean_lib RfcRefines

@[default_target] lean_lib LayerRfc

@[default_target] lean_lib LayerJoin
