import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require byteStreamSpec from "../../../core/verification/byte-stream-spec"
require admissionSpec from "../../../core/verification/admission-spec"
require protoSshSpec from "../../../protocols/ssh/verification/spec"

package sshProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib SshEngineSpec

-- The Aeneas translation of engines/ssh/src (cargo xtask aeneas engine-ssh).
@[default_target] lean_lib FictionetEngineSsh

-- The translated engine against SshEngineSpec: containers, the relation,
-- the constructor (Starts) and whole steps (Refines), and a concrete run.
@[default_target] lean_lib SshRefines

@[default_target] lean_lib SshCapacity

@[default_target] lean_lib SshSatisfiable

@[default_target] lean_lib SshMemory

@[default_target] lean_lib SshProgress

@[default_target] lean_lib SshByteStream

@[default_target] lean_lib SshIdentification

@[default_target] lean_lib SshPacketFraming

@[default_target] lean_lib SshPacketCipher

@[default_target] lean_lib SshPacketOpening

@[default_target] lean_lib SshPacketReceiver

@[default_target] lean_lib SshReceiveKeys

@[default_target] lean_lib SshPacketContinuity

@[default_target] lean_lib SshPacketStart

@[default_target] lean_lib SshTransportCapacity

@[default_target] lean_lib SshLocalKeys

@[default_target] lean_lib SshOutputCapacity

@[default_target] lean_lib SshReadyCapacity

@[default_target] lean_lib SshNoticeCapacity

-- channelLimit and bufferLimit hold in every reachable state; a full buffer
-- is released by reading.
@[default_target] lean_lib SshChannelCapacity

-- A wait on a full buffer ends in every conforming run that drains notices.
@[default_target] lean_lib SshReadRelease

-- Random draws: each reads the current counter, and no index repeats.
@[default_target] lean_lib SshDraws

-- RFC 4251 section 9.3.3: no two drained packets share epoch and sequence number.
@[default_target] lean_lib SshSequences

-- Check 5: counted engine functions and the whole-step work bound.
@[default_target] lean_lib SshWork

-- The earlier local WINDOW_ADJUST check, proved equal to the shared grant it
-- now uses. Nothing imports it.
@[default_target] lean_lib SshCreditEquivalence

-- The successor of the retire step as it was before it used the shared
-- erasure, and its equivalence with it. Nothing imports it.
@[default_target] lean_lib SshRetirementEquivalence

-- Channel-number allocation as it was before it used the shared free-identifier
-- search, and its equivalence with it. Nothing imports it.
@[default_target] lean_lib SshIdsEquivalence
