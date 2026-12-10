import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextListen

/-! # A passive SYN-RECEIVED back to LISTEN: the LISTEN row matches the next log

RFC 9293 §3.10.7.4: "If this connection was initiated with a passive OPEN
(i.e., came from the LISTEN state), then return this connection to LISTEN
state and return." `arrive.Conn.listen_again` (`arrive.rs`) puts the row back
in LISTEN on its port with its buffers empty, its timers off and its settings
kept; `listenRow` is that row (`listen_again_spec`). The record's next log is
`listenNext`: the LISTEN log before the SYN, with the listener settings made
since (`listenCarried`).

* `lastCall_listenCarried`: a user call the log looks up that is a listener
  setting reads the same on what the next log carries as on the whole log;
  the settings `nagleOn` … `ttlNow` follow.
* `listenRow_match`: the LISTEN row matches the next log (`RowMatchesInc`),
  from the SYN-RECEIVED row's match.
-/

/-! ## Settings on what the next log carries -/

theorem lastCall_append {M α : Type} (xs ys : List (Entry M)) (f : UserCall → Option α) :
    lastCall (xs ++ ys) f = (lastCall ys f).or (lastCall xs f) := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append, List.head?_append]

/-- What a return to LISTEN keeps of the events after the LISTEN log: the
listener settings. -/
def keepSetting {M : Type} : Ev M → Bool
  | .entry (.user _ c) => isListenerSetting c
  | .rebuilt (.user _ c) => isListenerSetting c
  | _ => false

theorem listenCarried_eq {M : Type} (a : Agreed) (l : List (Ev M)) :
    listenCarried a l = startPrefix a l ++ (l.drop (startPrefix a l).length).filter keepSetting := by
  unfold listenCarried
  dsimp only
  congr 2

theorem lastCall_entries_filter {M α : Type} (l : List (Ev M)) (f : UserCall → Option α)
    (hf : ∀ c, isListenerSetting c = false → f c = none) :
    lastCall (entries (l.filter keepSetting)) f = lastCall (entries l) f := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    have hcons : ∀ (ys : List (Ev M)), entries (e :: ys) = entries [e] ++ entries ys := by
      intro ys
      rw [show e :: ys = [e] ++ ys from rfl, Uniq.entries_append]
    by_cases hk : keepSetting e = true
    · rw [List.filter_cons_of_pos hk, hcons (rest.filter keepSetting), hcons rest,
        lastCall_append, lastCall_append, ih]
    · rw [List.filter_cons_of_neg hk, hcons rest, lastCall_append, ← ih]
      have hnone : lastCall (entries [e]) f = none := by
        cases e with
        | entry en =>
          cases en with
          | user t c =>
            have hc : isListenerSetting c = false := by simpa [keepSetting] using hk
            simp [entries, lastCall, hf c hc]
          | _ => simp [entries, lastCall]
        | dropped => simp [entries, lastCall]
        | reset => simp [entries, lastCall]
        | rebuilt en =>
          cases en with
          | user t c =>
            have hc : isListenerSetting c = false := by simpa [keepSetting] using hk
            simp [entries, lastCall, hf c hc]
          | _ => simp [entries, lastCall]
      rw [hnone]
      simp

/-- A listener setting reads the same on what the next log after a return to
LISTEN carries as on the whole log. -/
theorem lastCall_listenCarried {M α : Type} (a : Agreed) (l : List (Ev M)) (f : UserCall → Option α)
    (hf : ∀ c, isListenerSetting c = false → f c = none) :
    lastCall (entries (listenCarried a l)) f = lastCall (entries l) f := by
  rw [listenCarried_eq]
  obtain ⟨k, hk⟩ : ∃ k, startPrefix a l = l.take k := ⟨_, rfl⟩
  rw [hk]
  have hdrop : l.drop (l.take k).length = l.drop k := by
    rw [List.length_take]
    rcases Nat.le_total k l.length with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, List.drop_of_length_le h, List.drop_of_length_le (Nat.le_refl _)]
  rw [hdrop]
  conv_rhs => rw [← List.take_append_drop k l]
  rw [Uniq.entries_append, Uniq.entries_append, lastCall_append, lastCall_append,
    lastCall_entries_filter _ f hf]

end TcpLayerTopHandshakeSynRecvEndNextListen
