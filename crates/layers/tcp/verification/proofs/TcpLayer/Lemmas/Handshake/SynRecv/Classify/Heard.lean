import TcpLayer.Effect.Arrive.RetryPassiveSyn
import TcpLayer.Lemmas.Close.Arrive.Spec.Frames
import TcpLayer.Lemmas.Data.EcnRefused
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec

/-! # What the peer's repeated SYN leaves of a row

A SYN-RECEIVED row that gets the peer's opening SYN again takes what that SYN says about ECN
(RFC 3168 section 6.1.1.1) before anything else. The row left, `heardRow`, has ECN off when the
SYN refuses it, and its cold mask is computed again. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerTopDataGeneralClassify (NonProcRow)
open TcpLayerEcnRefused (refusesEcn)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvHeard

variable {B E : Type}

/-- The row after the repeated SYN: ECN off when `off`, the cold mask `mask`. -/
def heardRow (off : Bool) (mask : U8) (row : conn.Conn B E) : conn.Conn B E :=
  { TcpEffect.ecnOffIf off row with incarnation.cold_mask := mask }

/-- The computed mask is right for the row left and keeps the bits that are no summary of it. -/
structure HeardMask (off : Bool) (mask : U8) (row : conn.Conn B E) : Prop where
  cold : ColdMaskSound (heardRow off mask row)
  deferred : (mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val)
  limited : (mask.val &&& conn.COLD_LIMITED.val) = (row.cold_mask.val &&& conn.COLD_LIMITED.val)
  iw : (mask.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val)

/-- The row a repeated SYN leaves. -/
theorem heard_of_repeated {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row heard : conn.Conn B E} {seg : arrive.Seg} (sound : ColdMaskSound row)
    (run : TcpEffect.repeatedSynEcn iR iM eR eM row seg = ok heard) :
    ∃ mask, heard = heardRow (!TcpEffect.ecnSetupPair seg) mask row ∧
      HeardMask (!TcpEffect.ecnSetupPair seg) mask row := by
  unfold TcpEffect.repeatedSynEcn at run
  cases pair : TcpEffect.ecnSetupPair seg <;> rw [pair] at run
  · obtain ⟨mask, refresh, deferred, cold⟩ :=
      TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM (TcpEffect.ecnOffIf true row)
    exact ⟨mask, TcpLayerArrive.ok_inj (run.symm.trans refresh), cold, deferred,
      TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of iR iM eR eM (TcpEffect.ecnOffIf true row) mask refresh,
      TcpLayerTopTimersTickRow.refresh_cold_mask_iw_of iR iM eR eM (TcpEffect.ecnOffIf true row) mask refresh⟩
  · exact ⟨row.cold_mask, (TcpLayerArrive.ok_inj run).symm, sound, rfl, rfl, rfl⟩

/-- Of a SYN that opens again, the flags the native code reads are those that refuse ECN. -/
theorem refusal_of_retry {seg : arrive.Seg} {a : Agreed} {p : List Event} {x : Rx}
    (same : SegRel seg x.seg) (retry : passiveSynRetry a p x = true) :
    (!TcpEffect.ecnSetupPair seg) = refusesEcn p x := by
  rw [passiveSynRetry_eq] at retry
  have flags := retry
  simp only [repeatsOpeningSyn, Bool.and_eq_true, Bool.not_eq_true'] at flags
  have syn := flags.1.1.1.2
  have noAck := flags.1.1.2
  simp only [refusesEcn, retry, TcpEffect.ecnSetupPair_bits, Segment.isNonEcnSetup,
    Segment.isEcnSetup, Segment.isEcnSetupSyn, Segment.isEcnSetupSynAck, Segment.isInitialSyn,
    Segment.isSynAck, Segment.isSyn, syn, noAck, Bool.true_and, Bool.not_false, Bool.false_and,
    Bool.or_false, Bool.and_true]
  rw [same.flags]
  rfl

/-- The row left differs from the row with its ECN setting in the cold mask alone. -/
theorem HeardMask.nonProc {off : Bool} {mask : U8} {row : conn.Conn B E}
    (kept : HeardMask off mask row)
    (challenge : row.challenge.count.val ≤ row.settings.challenge_limit.val) :
    NonProcRow (TcpEffect.ecnOffIf off row) (heardRow off mask row) :=
  ⟨rfl, id, id, challenge, ⟨rfl, rfl⟩, kept.deferred, kept.cold, kept.limited, kept.iw⟩

end TcpLayerTopHandshakeSynRecvHeard
