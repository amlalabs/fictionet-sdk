import TcpLayer.Lemmas.Row.Iw.LtOpen
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx

/-! # A log that counts no duplicate ACK (`NoDups`)

Neither RFC 5681's count (`dupAcks`) nor RFC 6675's (`sackDupAcks`) is on. An ACK of new data and
a timeout restart both; an arrival adds to them only with data outstanding after it. -/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

def NoDups (a : Agreed) (tr : List (Entry Msg)) : Prop := dupAcks a tr = 0 ∧ sackDupAcks a tr = 0

variable {a : Agreed} {tr : List (Entry Msg)}

/-- Entries that are no arrival and no timeout. -/
theorem NoDups.append {es : List (Entry Msg)} (h : NoDups a tr)
    (neutral : ∀ e ∈ es, (∀ x m, e ≠ .received x m) ∧ ∀ t, e ≠ .timerExpired t) :
    NoDups a (tr ++ es) := by
  refine ⟨?_, (TcpLayerTopRowSackDup.sackDupAcks_append_neutral a tr es neutral).trans h.2⟩
  have dups := h.1
  clear h
  induction es generalizing tr with
  | nil => simpa using dups
  | cons e es ih =>
    rw [List.append_cons]
    have now := neutral e List.mem_cons_self
    exact ih (fun x hx => neutral x (List.mem_cons_of_mem e hx))
      ((dupAcks_snoc_nonrx a tr e now.1 now.2).trans dups)

theorem noDups_snoc_timer (t : Nat) : NoDups a (tr ++ [.timerExpired t]) := by
  refine ⟨?_, TcpLayerTopRowSackDup.sackDupAcks_snoc_timerExpired a tr t⟩
  unfold dupAcks
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- An arrival that is no duplicate under either count. -/
theorem noDups_snoc_received {x : Rx} {m : RecvMore}
    (old : acksNew a (proj tr) x = false → NoDups a tr ∧ isDuplicateAck a (proj tr) x = false)
    (sack : isSackDupAck a tr x = false) : NoDups a (tr ++ [.received x m]) := by
  unfold NoDups
  rw [dupAcks_snoc_received, TcpLayerTopRowSackDup.sackDupAcks_snoc]
  cases new : acksNew a (proj tr) x with
  | true => simp [sack, new]
  | false => simp [sack, (old new).2, (old new).1.1, (old new).1.2]

/-- An arrival that leaves nothing outstanding. -/
theorem noDups_snoc_idle {x : Rx} {m : RecvMore}
    (idle : (sndState a (proj tr ++ [.received x])).una = (sndState a (proj tr)).nxt)
    (old : acksNew a (proj tr) x = false →
      NoDups a tr ∧ (sndState a (proj tr)).una = (sndState a (proj tr)).nxt) :
    NoDups a (tr ++ [.received x m]) := by
  refine noDups_snoc_received (fun same => ⟨(old same).1, ?_⟩) ?_
  · simp [isDuplicateAck, (old same).2]
  · simp [isSackDupAck, idle, TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]

/-- With no duplicate ACK counted the rule allows no Limited Transmit send. -/
theorem NoDups.not_allowed (h : NoDups a tr) : limitedTransmitAllowed a tr = false := by
  simp [limitedTransmitAllowed, h.1, h.2]

end TcpLayerTopRowRecovery
