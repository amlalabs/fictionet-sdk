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

The clause as typed is false for every cookie open
(`seated_final_not_karnUnsampled`, KarnFalse.lean): the rebuilt <SYN,ACK> is a
once-sent segment with no RTT sample after it (native: Karn off and no RTT
estimate on all 210,698 seated rows, probe/opus-pl-p5e3). It is restated with
the cookie exemption of `PendingRttSamplesOkWith` (RULINGS_NOPENDING_AND_KARN
item 2, PL_HISTORY_KARN); until then `seated_final_records` takes the final
row's `KarnUnsampled` as its named hypothesis `karn`. This file keeps the
index facts about the opened log.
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

#print axioms sent_index
#print axioms reactionEnd_le
#print axioms sndState_rsy_una

end

end TcpLayerCookieRecords
