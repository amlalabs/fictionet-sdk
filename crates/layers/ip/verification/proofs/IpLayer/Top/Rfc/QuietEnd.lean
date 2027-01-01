import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.IpRelDeferred
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Step.Send
import IpLayer.Step.Prepare

/-! # What a quiet IP layer with no wake leaves (`Machines.Calls.QuietEnd`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- With no wake, IP owes nothing and holds no reassembly, so what follows from that (`finished`)
holds; or it owes a message the layer below answered "later" for, and once that is released
(`unblocked`) its wake is finite. -/
theorem ip_quiet_end (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (hinv : IpInv mem c e4 e6 g4 g6 s q)
    {w : U64}
    (hw_ok : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem).LayerInst.wake s = ok w)
    (hw_max : w.val = U64.max) {finished : Prop} (rest : q.owed = [] → q.reasm = [] → finished) :
    Machines.Calls.QuietEnd true (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem) s finished := by
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  obtain ⟨w0, hwk⟩ := wake_spec mem c e4 e6 g4 g6 s q hinv
  have hw0_ok := hwk.wake_eq
  have hw0_max := hwk.max_idle
  dsimp only at hw_ok
  rw [hw_ok, Result.ok.injEq] at hw0_ok; subst hw0_ok
  by_cases hq1_nil : q.owed = []
  · exact Or.inl (rest hq1_nil (hw0_max hq1_nil hw_max).1)
  · -- Owed after a `none`: the layer below deferred it. With no retry the wake
    -- is then not never; with a retry kept for the layer below, the release
    -- of the deferral (`unblocked`) leaves the message due at once.
    have owes : ¬ IpEffect.OwesNone s.host := fun none_ =>
      hq1_nil (hinv.owed.nil_iff.mpr (IpEffect.owes_none_val.mp none_).2)
    have hpos : 0 < U64.max := by simp [U64.max, U64.numBits]
    cases hretry : s.retry with
    | none =>
      exfalso
      by_cases hl : IpEffect.DeferredLive s
      · have := (hwk.owed_deferred owes hretry hl).2; omega
      · have := hwk.owed_zero owes hretry hl; omega
    | some _ =>
      obtain ⟨w1, hwk1⟩ := wake_spec mem c e4 e6 g4 g6 _ q
        (ipInv_with_retry hinv core.num.U64.MAX none)
      have hz := hwk1.owed_zero owes rfl (fun hl => hl.1 hmax64)
      exact Or.inr ⟨_, w1, IpEffect.ip_unblocked_effect mem s, hwk1.wake_eq, by omega⟩

end IpLayerTop
