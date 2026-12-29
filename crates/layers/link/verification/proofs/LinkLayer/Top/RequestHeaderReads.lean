import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.FreePlace
import LinkLayer.Effect.RequestHeader
import LinkLayer.Lemmas.Arp.NextArp

/-! # What the search for an ARP request to write reads

`Link::request_header` that finds nothing and changes nothing finds nothing in another link with the same clock, ARP table and
ring of what is owed up. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

theorem request_header_none_reads {s t : lm.State} (now : t.now = s.now) (due : t.arp_due = s.arp_due)
    (rows : t.neighbours = s.neighbours) (addresses : t.addresses_len = s.addresses_len) (ring : t.owed_up = s.owed_up)
    (start : t.owed_up_start = s.owed_up_start) (count : t.owed_up_len = s.owed_up_len) (hold : t.unreachable_ms = s.unreachable_ms)
    (run : Link.request_header lm.mem s = ok (none, s)) : Link.request_header lm.mem t = ok (none, t) := by
  rw [request_header_effect] at run ⊢
  cases run with
  | early before => exact .early (by rw [now, due]; exact before)
  | @scanned scan _ _ late fail idle =>
    have rest := idle.frame
    have stays : scan = s := by
      rw [fail_due_arp_frame lm.mem fail, ← congrArg Link.neighbours rest, ← congrArg Link.owed_up rest, ← congrArg Link.owed_up_len rest]
    subst stays
    obtain ⟨after, out, idle⟩ : ∃ after, scan = after ∧ RequestHeaderScan lm.mem scan scan.now none after := ⟨scan, rfl, idle⟩
    cases idle with
    | @idle _ places next place wanted len missing nextArp free =>
      have wake : idleDue next t.now place places = t.arp_due := by
        rw [now, due]; exact (congrArg Link.arp_due out).symm
      rw [← now] at late fail wanted free
      rw [← due] at late
      have run := RequestHeaderRun.scanned (mem := lm.mem) (s := t) (s1 := t) late
        (by rw [fail_due_arp_reads lm.mem rows ring start count hold, fail, bind_tc_ok, ← rows, ← ring, ← count])
        (.idle (by unfold Link.wanted at wanted ⊢; rw [neighbours_len_same lm.mem rows, addresses, rows]; exact wanted)
          ((neighbours_len_same lm.mem rows).trans len) missing ((next_arp_same rows addresses).trans nextArp)
          ((free_place_same lm.mem rows _).trans free))
      rw [wake] at run
      exact run

end LinkLayerTop
