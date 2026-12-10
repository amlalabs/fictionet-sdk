import TcpLayer.Lemmas.Handshake.Cookie.Records.Ctx
import TcpLayer.Lemmas.Handshake.Cookie.SeatNoPending
import TcpLayer.Lemmas.Handshake.Cookie.TraceState
import TcpLayer.Lemmas.Handshake.Cookie.TraceFacts
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs

/-!
# Karn's marker of the final row after a seated cookie confirmation

RFC 6298 section 3 (Karn's algorithm, `RowRecovery.karn_unsampled`): a
once-sent stream send that occupies sequence space and has no RTT sample,
loss, timeout or retransmission after it in the log was sent while Karn's
marker is on. The record's log after a seated confirmation (`openInc ..`) has
one send: the rebuilt <SYN,ACK> `s`, which the <ACK> `y` acknowledges.

The clause reads the record's pending RTT obligation: whether the
acknowledged <SYN,ACK> got its sample. That is `PendingRttSamplesOkWith` of
the record's pending obligations, here the one named hypothesis `npo`
(`TcpLayerCookieShape.SeatNoPending`): it gives an RTT sample in the
<ACK>'s burst, so the <SYN,ACK> is no unsampled send (`KarnEv`), and the
clause holds for every row.

`npo` is the clause as typed today, without the cookie exemption of
`PendingRttSamplesOkWith` (RFC 4987 section 3.6, rfc/tcp/DEVIATIONS.md entry
5: the cookie <SYN,ACK> owes no sample). Natively the <ACK> takes no sample
(`TcpLayerCookieFinal.seated_rtt_none`) and the final row's marker is off
(probe/opus-pl-p5e3: Karn off on all 210,698 seated confirmations); with the
exemption `npo` gives no sample, and `KarnUnsampled` of the final row against
a log without one is false. The restatement of `SeatNoPending` at the
record's cookie flag has to restate this clause at the same flag.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerCookieSeatedPremises TcpLayerCookieShape
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

namespace TcpLayerCookieRecords

section Log

variable {tr0 es : List (Entry Msg)} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore}
  {y : Rx} {ym : RecvMore}

/-- The one send of the opened log is the rebuilt <SYN,ACK>. -/
theorem sent_index (clean : ∀ e ∈ tr0, TcpLayerCookieTrace.ListenEntry e)
    (hes : ∀ e ∈ es, ReactEntry e) {i : Nat} {z : Tx} {m : SendMore}
    (h : ((tr0 ++ [.received r rm, .sent s sm, .received y ym]) ++ es)[i]? = some (.sent z m)) :
    i = tr0.length + 1 ∧ z = s ∧ m = sm := by
  by_cases hi : i < tr0.length + 3
  · rw [List.getElem?_append_left (by simpa using hi)] at h
    rcases TcpLayerCookieTrace.get3 h with ⟨_, hp⟩ | ⟨_, he⟩ | ⟨hi', he⟩ | ⟨_, he⟩
    · have hl := clean _ (List.mem_of_getElem? hp)
      simp [TcpLayerCookieTrace.ListenEntry] at hl
    · cases he
    · cases he
      exact ⟨hi', rfl, rfl⟩
    · cases he
  · rw [List.getElem?_append_right (by simp; omega)] at h
    rcases hes _ (List.mem_of_getElem? h) with ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ |
      ⟨_, _, he⟩ <;> cases he

/-- The one send before the <ACK> is the rebuilt <SYN,ACK>. -/
theorem sent_index_rs (clean : ∀ e ∈ tr0, TcpLayerCookieTrace.ListenEntry e) {i : Nat} {z : Tx}
    {m : SendMore} (h : (tr0 ++ [.received r rm, .sent s sm])[i]? = some (.sent z m)) :
    i = tr0.length + 1 := by
  by_cases hi : i < tr0.length
  · rw [List.getElem?_append_left hi] at h
    have hl := clean _ (List.mem_of_getElem? h)
    simp [TcpLayerCookieTrace.ListenEntry] at hl
  · rw [List.getElem?_append_right (by omega)] at h
    rcases (show i - tr0.length = 0 ∨ i - tr0.length = 1 ∨ 2 ≤ i - tr0.length by omega) with
      h0 | h0 | h0
    · rw [h0] at h; cases h
    · omega
    · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

/-- A burst ends within the log. -/
theorem reactionEnd_le {Message : Type} (tr : List (Entry Message)) {j : Nat} (hj : j < tr.length) :
    reactionEnd tr j ≤ tr.length := by
  unfold reactionEnd
  dsimp only
  have h1 := (List.takeWhile_sublist (p := Entry.isReaction) (l := tr.drop (j + 1))).length_le
  simp only [List.length_drop] at h1
  omega

end Log

/-- The <ACK> acknowledges our <SYN>: SND.UNA moves to ISS + 1. -/
theorem sndState_rsy_una (a : Agreed) {r : Rx} {s : Tx} {y : Rx}
    (sh : TcpLayerCookieTrace.Shape r s y) :
    (sndState a [.received r, .sent s, .received y]).una = s.seg.header.seq + 1 := by
  rw [show [Event.received r, .sent s, .received y] = [.received r, .sent s] ++ [.received y] from rfl,
    TcpLayerCookieTrace.sndState_snoc']
  obtain ⟨hiss, huna, hnxt, hsa⟩ := TcpLayerCookieTrace.sndState_rs a sh
  have hk : s.seg.header.seq + 1 = y.seg.header.ack := by rw [sh.s_seq]; simp
  unfold sndStep
  simp only [sh.y_taken, sh.y_ack, hiss, beq_self_eq_true, Bool.true_and, Option.isSome_some,
    ↓reduceIte]
  have hlt : lt32 s.seg.header.seq (s.seg.header.seq + 1) = true := by
    have h := TcpLayerCookieTrace.lt32_pred (s.seg.header.seq + 1)
    rwa [show s.seg.header.seq + 1 - 1 = s.seg.header.seq by simp] at h
  rw [← hk, huna, hnxt, hlt, TcpLayerCookieTrace.le32_self']
  rfl

section
variable {M Bf Rn Rw Ow : Type}
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)}
  {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}

/-- **Karn's marker of the final row** against the opened log, from the
record's pending obligations `npo` (see the module comment). -/
theorem seated_final_karnUnsampled {c' : conn.Conn Bf Rn}
    (op : Opening laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y)
    {ym : RecvMore} {es : List (Entry Msg)} (hes : ∀ e ∈ es, ReactEntry e)
    (npo : SeatNoPending (openInc inc p a r rm s sm y ym es)) :
    TcpLayerTopRowRecovery.KarnUnsampled c' (openInc inc p a r rm s sm y ym es) := by
  intro _ _ i z n hi _ _ _ hnot
  exfalso
  apply hnot
  have clean := op.listenClean
  have sh := op.shape
  set tr0 := entries inc.log with htr0
  have hT : entries (openInc inc p a r rm s sm y ym es).log =
      (tr0 ++ [.received r rm, .sent s sm, .received y ym]) ++ es := by
    rw [openInc_entries, ← htr0]; simp
  set T := entries (openInc inc p a r rm s sm y ym es).log with hTdef
  rw [hT] at hi
  obtain ⟨hi1, hz, hn⟩ := sent_index clean hes hi
  rw [hz, hn] at hi
  subst hi1
  -- the record's pending RTT obligation
  obtain ⟨-, -, -, -, -, -, -, -, -, hrtt, -⟩ := npo
  have hlen : T.length = tr0.length + 3 + es.length := by rw [hT]; simp; omega
  have hTj : T[tr0.length + 2]? = some (.received y ym) := by
    rw [hT, List.getElem?_append_left (by simp)]
    exact TcpLayerCookieTrace.get3_c _ _ _ _
  have hTi : T[tr0.length + 1]? = some (.sent s sm) := by rw [hT]; exact hi
  have takeI : T.take (tr0.length + 1) = tr0 ++ [.received r rm] := by
    rw [hT, List.take_append_of_le_length (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    exact TcpLayerCookieTrace.take3_b _ _ _ _
  have takeJ : T.take (tr0.length + 2) = tr0 ++ [.received r rm, .sent s sm] := by
    rw [hT, List.take_append_of_le_length (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    exact TcpLayerCookieTrace.take3_c _ _ _ _
  have takeJ1 : T.take (tr0.length + 2 + 1) = tr0 ++ [.received r rm, .sent s sm, .received y ym] := by
    rw [hT, List.take_append_of_le_length (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    exact TcpLayerCookieTrace.take3_all _ _ _ _ (by omega)
  have projI : proj (T.take (tr0.length + 1)) = [.received r] := by
    rw [takeI, TcpLayerCookieTrace.proj_listen_append clean]; rfl
  have projJ : proj (T.take (tr0.length + 2)) = [.received r, .sent s] := by
    rw [takeJ, TcpLayerCookieTrace.proj_listen_append clean]; rfl
  have projJ1 : proj (T.take (tr0.length + 2 + 1)) = [.received r, .sent s, .received y] := by
    rw [takeJ1, TcpLayerCookieTrace.proj_listen_append clean]; rfl
  have hagr : (openInc inc p a r rm s sm y ym es).agreed = a := rfl
  obtain ⟨hissRS, hunaRS, hnxtRS, -⟩ := TcpLayerCookieTrace.sndState_rs a sh
  have hunaRSY := sndState_rsy_una a sh
  set q := s.seg.header.seq with hq
  have hlen1 : s.seg.segLen = 1 := by
    simp [Segment.segLen, sh.s_data, sh.s_flags, Cookie.synAckOnly]
  have hocc : occupies s.seg q = true := by
    rw [SendStream.occupies_toNat, hlen1, hq, UInt32.sub_self]; rfl
  have hocc_eq : ∀ y', occupies s.seg y' = true → y' = q := by
    intro y' hy
    rw [SendStream.occupies_toNat, hlen1] at hy
    have hz : (y' - q).toNat = 0 := by simpa using hy
    have h0 : y' - q = 0 := UInt32.toNat.inj (by rw [hz]; rfl)
    rw [← UInt32.sub_add_cancel y' q, h0]
    simp
  have hlt : lt32 q (q + 1) = true := by
    have h := TcpLayerCookieTrace.lt32_pred (q + 1)
    rwa [show q + 1 - 1 = q by simp] at h
  have hout : outstanding (sndState a [.received r, .sent s]) q = true := by
    unfold outstanding
    rw [hissRS, hunaRS, hnxtRS, SendStream.inRange32_toNat, UInt32.sub_self,
      UInt32.add_comm q 1, UInt32.add_sub_cancel]
    simp
  have hstream : streamSend a (proj (T.take (tr0.length + 1))) s.seg = true := by
    rw [projI]
    simp [streamSend, TcpLayerCookieTrace.sndState_r, TcpLayerCookieTrace.s_rst sh, TcpLayerCookieTrace.keepAliveForm_init]
  have once : sentOnce a (T.take (tr0.length + 2)) (tr0.length + 1) s := by
    intro j' _ hne z' m' hz'
    rw [takeJ] at hz'
    exact absurd (sent_index_rs clean hz') hne
  have hts : tsOkNow a (proj (T.take (tr0.length + 2 + 1))) = false := by
    rw [projJ1]; simp [tsOkNow, op.agreedTs]
  have possible : RttSamplingPossible a T (tr0.length + 1) (tr0.length + 2) := by
    refine ⟨fun _ => ⟨fun i' s' n' hi' hs' _ _ => ?_, fun k e hk1 hk2 _ => by omega,
      fun s0 n0 hs0 y' hy' => ?_⟩, fun h => by rw [hts] at h; cases h⟩
    · rw [hT] at hs'
      obtain ⟨rfl, rfl, rfl⟩ := sent_index clean hes hs'
      exact once
    · rw [takeJ] at hs0
      have hs0' : (tr0 ++ [Entry.received r rm, .sent s sm])[tr0.length + 1]? =
          some (.sent s sm) := by simp
      rw [hs0'] at hs0
      cases hs0
      rw [hocc_eq y' hy', projJ1, hunaRSY]
      exact hlt
  obtain ⟨k, hik, hkend, t, rt, hk⟩ := hrtt (tr0.length + 1) (tr0.length + 2) s sm y ym (by omega)
    hTi hTj (Or.inl rfl) hstream once
    ⟨q, hocc, by rw [projJ]; exact hout, by rw [projJ1, hagr, hunaRSY]; exact hlt⟩ possible
  exact Or.inl ⟨k, t, rt, hik, Nat.lt_of_lt_of_le hkend (reactionEnd_le T (by omega)), hk⟩

#print axioms sent_index
#print axioms reactionEnd_le
#print axioms sndState_rsy_una
#print axioms seated_final_karnUnsampled

end

end TcpLayerCookieRecords
