import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require entropySpec from "entropy-spec"
require timersSpec from "timers-spec"
require domainNamesSpec from "../../rfc/domain-names"
require serialArithmeticSpec from "serial-spec"
require sharedRttSpec from "rtt-spec"
require byteStreamSpec from "byte-stream-spec"
require cryptoSpec from "crypto-spec"

package coreProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib FictionetCore

@[default_target] lean_lib DomainNameProofs

@[default_target] lean_lib DomainNameSyntax

@[default_target] lean_lib DomainNameSyntaxFacts

@[default_target] lean_lib DomainNameEncoding

@[default_target] lean_lib DomainNameEncodingFacts

@[default_target] lean_lib DomainNameSniFacts

@[default_target] lean_lib DomainNameSni

@[default_target] lean_lib DomainNameUriFacts

@[default_target] lean_lib DomainNameUri

@[default_target] lean_lib DomainNameMatchFacts

@[default_target] lean_lib DomainNameMatch

@[default_target] lean_lib DomainNameHostFacts

@[default_target] lean_lib DomainNameHost

@[default_target] lean_lib DomainNameConforms

@[default_target] lean_lib Table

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

@[default_target] lean_lib LivenessExample

@[default_target] lean_lib ExampleSpec

@[default_target] lean_lib Example

@[default_target] lean_lib Entropy

@[default_target] lean_lib EntropyFacts

@[default_target] lean_lib TimersFacts

@[default_target] lean_lib Timers

@[default_target] lean_lib Serial

@[default_target] lean_lib SerialFacts

@[default_target] lean_lib RttProofs

@[default_target] lean_lib RttFacts

@[default_target] lean_lib RttAdapter

@[default_target] lean_lib QuicRttFacts

@[default_target] lean_lib QuicRttProofs

@[default_target] lean_lib QuicRttTimers

@[default_target] lean_lib QuicRttAck

@[default_target] lean_lib QuicRttAdapter

@[default_target] lean_lib CreditProofs

@[default_target] lean_lib ReceiveBufferFacts

@[default_target] lean_lib ReceiveBufferProofs

@[default_target] lean_lib OctetsProofs

@[default_target] lean_lib BuffersProofs

@[default_target] lean_lib Crypto

@[default_target] lean_lib CryptoTls13

@[default_target] lean_lib CryptoObligations

@[default_target] lean_lib CryptoVectors

@[default_target] lean_lib CryptoSha1

@[default_target] lean_lib PipeProofs

@[default_target] lean_lib PipeFailure

@[default_target] lean_lib PipeClosing

@[default_target] lean_lib PipeMemory

@[default_target] lean_lib PipeKept

@[default_target] lean_lib PipeStep

@[default_target] lean_lib PipeDrain

@[default_target] lean_lib LinesExample

@[default_target] lean_lib Answers

@[default_target] lean_lib AnswersWorked

@[default_target] lean_lib AnswersFork

@[default_target] lean_lib Kept

@[default_target] lean_lib Pool

@[default_target] lean_lib RfcRefines
