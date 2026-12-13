import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section ValidSentAndMinimalResidual

/-- The first SYN,ACK among the sent segments is the first SYN,ACK among our SYNs. -/
theorem find_synAck_ourSyns (xs : List Tx) (first : Tx)
    (h : xs.find? (fun u => u.seg.isSynAck) = some first) :
    ((xs.map (·.seg)).filter (·.isSyn)).find? (·.isSynAck) = some first.seg := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.find?_cons] at h
    simp only [List.map_cons, List.filter_cons]
    by_cases hy : y.seg.isSynAck = true
    · simp only [hy] at h
      obtain rfl := Option.some.inj h
      have hs : y.seg.isSyn = true := by
        unfold Segment.isSynAck at hy; unfold Segment.isSyn; exact (Bool.and_eq_true _ _ |>.mp hy).1
      simp [hs, hy]
    · simp only [hy] at h
      by_cases hs : y.seg.isSyn = true
      · simp [hs, hy, ih h]
      · simp [hs, ih h]

/-- With no SYN,ACK among the sent segments and no initial SYN among our SYNs, we sent no SYN. -/
theorem ourSyns_nil_of_none (xs : List Tx)
    (h1 : xs.find? (fun u => u.seg.isSynAck) = none)
    (h2 : ((xs.map (·.seg)).filter (·.isSyn)).any (·.isInitialSyn) = false) :
    (xs.map (·.seg)).filter (·.isSyn) = [] := by
  rw [List.filter_eq_nil_iff]
  intro s hs hsyn
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
  have hna : ¬ y.seg.isSynAck = true := by
    have := List.find?_eq_none.mp h1 y hy
    simpa using this
  have hni : y.seg.isInitialSyn = false := by
    rw [List.any_eq_false] at h2
    have := h2 y.seg (List.mem_filter.mpr ⟨hs, hsyn⟩)
    simpa using this
  unfold Segment.isSynAck at hna
  unfold Segment.isInitialSyn at hni
  unfold Segment.isSyn at hsyn
  cases hk : y.seg.header.flags.ack <;> simp_all

/-- `keepAliveForm`'s parts: SYN acknowledged, SND.UNA = SND.NXT, SEG.SEQ = SND.NXT - 1. -/
private theorem keepAliveForm_parts {st : SndState} {sg : Segment}
    (h : keepAliveForm st sg = true) :
    st.synAcked = true ∧ st.una = st.nxt ∧ sg.header.seq = st.nxt - 1 := by
  unfold keepAliveForm at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.2⟩

/-- A segment of keep-alive form (RFC 9293 section 3.8.4) that the row emits is the native
keep-alive plan (`plan_new`): SEG.SEQ = SND.NXT - 1 with SND.MAX = SND.UNA, no text, a bare ACK. -/
theorem emit_keepAlive_plan {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {pl : output.Plan} {seg : Segment}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hc3 : (row.incarnation.send.una.val ≤ pl.seq.val ∧
      (row.incarnation.send.next.val ≤ pl.seq.val ∨ 0 < pl.text.val ∨
        (pl.flags &&& arrive.FIN) ≠ 0#u8)) ∨
      (pl.seq.val + 1 = row.incarnation.send.next.val ∧
        row.incarnation.send.max = row.incarnation.send.una ∧
        pl.text.val = 0 ∧ pl.flags = arrive.ACK))
    (hseq : seg.header.seq = UInt32.ofNat pl.seq.val)
    (hle : pl.seq.val ≤ row.incarnation.send.max.val)
    (hiss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (_huna_nxt : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (_hnxt_max : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val +
      finRoom row.incarnation.send.fin ≤ 1073741826)
    (hka : keepAliveForm (sndState inc.agreed inc.proto) seg = true) :
    pl.seq.val + 1 = row.incarnation.send.next.val ∧ row.incarnation.send.max = row.incarnation.send.una ∧
      pl.text.val = 0 ∧ pl.flags = arrive.ACK := by
  have a_iss : row.send.iss.val = row.incarnation.send.iss.val := rfl
  have a_una : row.send.una.val = row.incarnation.send.una.val := rfl
  have a_max : row.send.max.val = row.incarnation.send.max.val := rfl
  obtain ⟨hsa, hun, hsq⟩ := keepAliveForm_parts hka
  rcases hc3 with ⟨hge, _⟩ | h
  · exfalso
    by_cases hm : row.send.iss.val < row.send.max.val
    · obtain ⟨_, hsu, hsn, _⟩ := hrm0.snd_sync hft hm
      rw [hsu, hsn] at hun
      have hu := congrArg UInt32.toNat hun
      rw [TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32] at hu
      have hmu : row.incarnation.send.max.val = row.incarnation.send.una.val := by omega
      rw [hseq, hsn] at hsq
      have hq := congrArg UInt32.toNat hsq
      rw [TcpLayerArrive.ofNat32, UInt32.toNat_sub, TcpLayerArrive.ofNat32] at hq
      have h1v : (1 : UInt32).toNat = 1 := rfl
      rw [h1v] at hq
      omega
    · have hmi : row.send.max.val = row.send.iss.val := by omega
      have hnil := (hrm0.unsent_syn_no_syns hft hmi).1
      rw [TcpProtoSpec.sndState_synAcked_false_of_ourSyns_nil _ _ hnil] at hsa
      cases hsa
  · exact h

end ValidSentAndMinimalResidual
end TcpLayerTopTimersRowEmitResidual
