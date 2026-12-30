import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.Merge
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.StationSend

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

This file: `request_header_spec_with_nd`, `request_header_spec`, `request_header_preserves_resolution_capacity`, `merge_no_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState LinkLayerReceive

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

/-- What `request_header_spec_with_nd` gives about `o`, `s'`, `es`, `q'`. -/
structure RequestHeaderSpecWithNdPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)) (s' : lm.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : fictionet_layer_link.Link.request_header lm.mem s = ok (o, s')
  frame : s' = { s with
      neighbours := s'.neighbours
      owed_up := s'.owed_up
      owed_up_len := s'.owed_up_len
      arp_due := s'.arp_due }
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : ArpSilentAt c s.now es
  inv : StateInv c s' q'
  some_header : (∀ hd, o = some hd → hd = ⟨MIN_FRAME, (), 0#usize⟩ ∧
      ∃ idx, fictionet_layer_link.Link.wanted lm.mem s' s'.now = ok idx ∧ idx.val < s'.neighbours.val.length)
  none_header : (o = none →
      (s.now.val < U64.max / 2 → s.now.val < s'.arp_due.val ∨ ExhaustedArpRow s') ∧
      (s'.arp_due.val = U64.max → s'.addresses_len.val = 0 ∨
        ∀ n ∈ s'.neighbours.val, ¬ (isPending n.kept ∧ n.want = .Yes)))
  nd_stable : ArpPreservesNdAt c s.now q q'

theorem request_header_spec_with_nd {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ o s' es q', RequestHeaderSpecWithNdPost c s q o s' es q' := by
  by_cases early : s.now < s.arp_due
  · refine ⟨none, s, [], q, { run := ?_, frame := rfl, runs := .nil rfl, silent := by simp [ArpSilentAt],
                              inv := inv, some_header := (fun _ impossible => by cases impossible),
                              none_header := (fun _ => ⟨fun _ => Or.inl early, fun never => ?_⟩),
                              nd_stable := fun _ _ => rfl }⟩
    · exact (request_header_effect lm.mem s none s).mpr (.early early)
    by_cases noLocal : s.addresses_len.val = 0
    · exact Or.inl noLocal
    · right
      intro row member ⟨unresolved, wanted⟩
      have bound := inv.arp_due_bound (Nat.pos_of_ne_zero noLocal) row member unresolved wanted
      unfold activeAt at bound
      have := u64_max_nat
      omega
  · obtain ⟨scanned, failed, run, trace⟩ := fail_due_arp_read s s.now inv.owed_up_start_lt inv.owed_up_len_le
    obtain ⟨es, q1, scan_post⟩ := arp_failure_scan_runs trace inv rfl
    have scannedInv := scan_post.inv
    have frame := scan_post.frame
    have now : scanned.now = s.now := by conv_lhs => rw [frame]
    obtain ⟨o, final, after_post⟩ := request_header_after_scan_spec scannedInv
    have fields := after_post.frame
    have available := after_post.header_some
    have absent := after_post.header_none
    refine ⟨o, final, es, q1, { run := ?_, frame := ?_, runs := scan_post.runs, silent := scan_post.silent,
                                inv := after_post.inv, some_header := ?_, none_header := ?_,
                                nd_stable := scan_post.nd_stable }⟩
    · refine (request_header_effect lm.mem s o final).mpr (.scanned early run ?_)
      rw [← now]
      exact after_post.run
    · calc
        final = { scanned with arp_due := final.arp_due } := fields
        _ = _ := by
          have rows : final.neighbours = scanned.neighbours := congrArg (·.neighbours) fields
          have queue : final.owed_up = scanned.owed_up := congrArg (·.owed_up) fields
          have length : final.owed_up_len = scanned.owed_up_len := congrArg (·.owed_up_len) fields
          rw [rows, queue, length, frame]
    · intro hd h
      obtain ⟨same, preserve, i, read, valid⟩ := available hd h
      exact ⟨same, i, by rw [preserve]; exact read, by rw [preserve]; exact valid⟩
    · intro h
      obtain ⟨progress, maxSpec⟩ := absent h
      refine ⟨fun time => ?_, fun timer => ?_⟩
      · have future := progress (by rwa [now])
        rw [now] at future
        rcases future with active | exhausted
        · exact Or.inl active
        · exact Or.inr (by rw [fields]; exact exhausted)
      · have maxed := maxSpec timer
        rw [fields]
        exact maxed

/-- What `request_header_spec` gives about `o`, `s'`, `es`, `q'`. -/
structure RequestHeaderSpecPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)) (s' : lm.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : fictionet_layer_link.Link.request_header lm.mem s = ok (o, s')
  frame : s' = { s with
      neighbours := s'.neighbours
      owed_up := s'.owed_up
      owed_up_len := s'.owed_up_len
      arp_due := s'.arp_due }
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : ArpSilentAt c s.now es
  inv : StateInv c s' q'
  some_header : (∀ hd, o = some hd → hd = ⟨MIN_FRAME, (), 0#usize⟩ ∧
      ∃ idx, fictionet_layer_link.Link.wanted lm.mem s' s'.now = ok idx ∧ idx.val < s'.neighbours.val.length)
  none_header : (o = none →
      (s.now.val < U64.max / 2 → s.now.val < s'.arp_due.val ∨ ExhaustedArpRow s') ∧
      (s'.arp_due.val = U64.max → s'.addresses_len.val = 0 ∨
        ∀ n ∈ s'.neighbours.val, ¬ (isPending n.kept ∧ n.want = .Yes)))

theorem request_header_spec {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ o s' es q', RequestHeaderSpecPost c s q o s' es q' := by
  obtain ⟨output, final, log, state, request_header_spec_with_nd_post⟩ :=
    request_header_spec_with_nd inv
  have run := request_header_spec_with_nd_post.run
  have physical := request_header_spec_with_nd_post.frame
  have runs := request_header_spec_with_nd_post.runs
  have silent := request_header_spec_with_nd_post.silent
  have valid := request_header_spec_with_nd_post.inv
  have available := request_header_spec_with_nd_post.some_header
  have absent := request_header_spec_with_nd_post.none_header
  exact ⟨output, final, log, state, { run := run,
                                      frame := physical,
                                      runs := runs,
                                      silent := silent,
                                      inv := valid,
                                      some_header := available,
                                      none_header := absent }⟩

/-- Preparing an ARP request preserves the reservations of waiting resolutions. -/
theorem request_header_preserves_resolution_capacity {c : _root_.Link.Calls.Config}
    {s final : lm.State} {q : _root_.Link.Calls.State} {output}
    (inv : StateInv c s q)
    (run : fictionet_layer_link.Link.request_header lm.mem s = ok (output, final))
    (cap : ResolutionCapacity s) : ResolutionCapacity final := by
  cases (request_header_effect lm.mem s output final).mp run with
  | early before => exact cap
  | @scanned s1 s2 o due fail scan =>
    obtain ⟨scanned, _, scanRun, trace⟩ :=
      fail_due_arp_read s s.now inv.owed_up_start_lt inv.owed_up_len_le
    rw [scanRun] at fail
    have sameScan := Result.ok_injective fail
    subst s1
    rw [scan.frame]
    exact (trace.preserves_capacity cap).frame rfl rfl (le_refl _)


/-- The held row `n` at `idx` that `merge` merged into: what it read, and
what it wrote (the row updated, or, when the lock holds, nothing). -/
structure MergeHeldRow (s : lm.State) (addr : U32) (link : Std.Array U8 6#usize)
    (announced : Announced) (s' : lm.State) (idx : Nat) (n : Neighbour) : Prop where
  inside : idx < s.neighbours.val.length
  read : s.neighbours.val[idx]? = some n
  resolved : n.kept = .Resolved
  address : n.address = addr
  live : s.now.val < n.until.val
  updated : mergeLocks announced n link s.now = false →
    s'.neighbours.val = s.neighbours.val.set idx
      { n with link := link, «until» := core.num.U64.saturating_add s.now s.keep_ms,
               updated := s.now }
  hint_updated : mergeLocks announced n link s.now = false →
    s'.neighbour_hint.at.val = idx ∧
    s'.neighbour_hint.address = addr ∧
    s'.neighbour_hint.link = link ∧
    s'.neighbour_hint.until = core.num.U64.saturating_add s.now s.keep_ms
  locked : mergeLocks announced n link s.now = true → s' = s

/-- What `merge_no_spec` gives about `merged`, `s'`. -/
structure MergeNoSpecPost (s : lm.State) (addr : U32) (link : Std.Array U8 6#usize)
    (announced : Announced) (merged : Bool) (s' : lm.State) : Prop where
  run : fictionet_layer_link.Link.merge lm.mem s addr link s.now .No announced = ok (merged, s')
  frame : s' = { s with neighbours := s'.neighbours, neighbour_hint := s'.neighbour_hint }
  merge_false : (merged = false → s' = s ∧
      ∀ n ∈ s.neighbours.val, n.address = addr → ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val))
  merge_true : (merged = true → ∃ idx n, MergeHeldRow s addr link announced s' idx n)

/-- A merge writes no failure. -/
theorem MergeNoSpecPost.failures_kept {s s' : lm.State} {addr : U32} {link : Std.Array U8 6#usize}
    {announced : Announced} {merged : Bool} (post : MergeNoSpecPost s addr link announced merged s') (n : Neighbour)
    (member : n ∈ s'.neighbours.val) : ∃ old ∈ s.neighbours.val, old.failed = n.failed := by
  cases merged with
  | false => exact ⟨n, (post.merge_false rfl).1 ▸ member, rfl⟩
  | true =>
    obtain ⟨_, old, held⟩ := post.merge_true rfl
    cases lock : mergeLocks announced old link s.now with
    | true => exact ⟨n, held.locked lock ▸ member, rfl⟩
    | false =>
      rw [held.updated lock] at member
      rcases List.mem_or_eq_of_mem_set member with there | rfl
      · exact ⟨n, there, rfl⟩
      · exact ⟨old, List.mem_of_getElem? held.read, rfl⟩

theorem merge_no_spec (s : lm.State) (addr : U32) (link : Std.Array U8 6#usize)
    (announced : Announced) (ordinary : fictionet_layer_link.Link.arp_group4 lm.mem s addr = ok false)
    (hnodup : ∀ i j, i < s.neighbours.val.length → j < s.neighbours.val.length → i ≠ j →
      ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
        n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address)
    (hused : s.neighbours_used.val ≤ s.neighbours.val.length ∧
      ∀ j, s.neighbours_used.val ≤ j → j < s.neighbours.val.length → ∀ n, s.neighbours.val[j]? = some n →
        n.kept = .Empty ∧ n.failed.until = 0#u64)
    (hhint : s.neighbour_hint.until ≠ 0#u64 →
      s.neighbour_hint.at.val < s.neighbours_used.val ∧
      ∃ n, s.neighbours.val[s.neighbour_hint.at.val]? = some n ∧
        n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
        n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until) :
    ∃ merged s', MergeNoSpecPost s addr link announced merged s' := by
  obtain ⟨idx, place_of_post⟩ := place_of_spec s addr hnodup hused hhint
  have hidx := place_of_post.run
  have hidx_le := place_of_post.idx_le
  have hidx_ok := place_of_post.found
  have hidx_prev := place_of_post.none_before
  have hlen := neighbours_len_eq s
  by_cases hlt8 : idx.val < s.neighbours.val.length
  · obtain ⟨n, hn_get, hne, haddr⟩ := hidx_ok hlt8
    by_cases hheld : n.kept = .Resolved ∧ s.now.val < n.until.val
    · have held : fictionet_layer_link.Link.held lm.mem s idx s.now = ok true := by
        rw [held_eq_spec, hn_get]
        simp [hheld]
      obtain ⟨heldResolved, heldLive⟩ := hheld
      obtain ⟨row, look, _⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.neighbours.to_slice idx (by rw [nb_slice_length]; exact hlt8))
      obtain rfl := Option.some.inj (hn_get.symm.trans (nb_index_bounds s.neighbours idx row look).2)
      cases lock : mergeLocks announced n link s.now with
      | true =>
        exact ⟨true, s, {
          run := (merge_effect lm.mem s addr link s.now .No announced true s).mpr
            (.locked ordinary hlen hidx held (mem_nb_ref s.neighbours) look lock)
          frame := rfl
          merge_false := nofun
          merge_true := fun _ => ⟨idx.val, n, {
            inside := hlt8
            read := hn_get
            resolved := heldResolved
            address := haddr
            live := heldLive
            updated := fun h => by rw [lock] at h; cases h
            hint_updated := fun h => by rw [lock] at h; cases h
            locked := fun _ => rfl }⟩ }⟩
      | false =>
        obtain ⟨⟨m, put⟩, write, _⟩ := LinkStationSend.ok_of_spec
          (Slice.index_mut_usize_spec s.neighbours.to_slice idx (by rw [nb_slice_length]; exact hlt8))
        obtain ⟨_, there, written⟩ := nb_index_mut_bounds s.neighbours idx m put write
        obtain rfl := Option.some.inj (hn_get.symm.trans there)
        let new : Neighbour := { n with link := link, «until» := mergeUntil s.now s.keep_ms, updated := s.now }
        let mid : lm.State := { s with neighbours := s.neighbours.back (put new) }
        have inside : idx.val < mid.neighbours.val.length := by rw [written new, List.length_set]; exact hlt8
        obtain ⟨found, again, _⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec mid.neighbours.to_slice idx (by rw [nb_slice_length]; exact inside))
        have at_ := (nb_index_bounds mid.neighbours idx found again).2
        rw [written new, List.getElem?_set_self hlt8] at at_
        obtain rfl := Option.some.inj at_
        have remember := (remember_neighbour_effect lm.mem mid _ idx).mpr (.ok (mem_nb_ref mid.neighbours) again)
        exact ⟨true, { mid with neighbour_hint := hintOf idx new }, {
          run := (merge_effect lm.mem s addr link s.now .No announced true _).mpr
            (.merged ordinary hlen hidx held (mem_nb_ref s.neighbours) look lock (mem_nb_mut s.neighbours) write remember)
          frame := rfl
          merge_false := nofun
          merge_true := fun _ => ⟨idx.val, n, {
            inside := hlt8
            read := hn_get
            resolved := heldResolved
            address := haddr
            live := heldLive
            updated := fun _ => written new
            hint_updated := fun _ => ⟨rfl, haddr, rfl, rfl⟩
            locked := fun h => by rw [lock] at h; cases h }⟩ }⟩
    · have held : fictionet_layer_link.Link.held lm.mem s idx s.now = ok false := by
        rw [held_eq_spec, hn_get]
        simp [hheld]
      refine ⟨false, s, { run := ((merge_effect lm.mem s addr link s.now .No announced false s).mpr
                            (.refused ordinary hlen hidx held rfl)),
                          frame := rfl, merge_false := fun _ => ⟨rfl, fun m hm hma hmh => ?_⟩,
                          merge_true := fun h => by cases h }⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      have hj8 : j < s.neighbours.val.length := hj
      by_cases hji : j = idx.val
      · subst hji
        have hmj : s.neighbours.val[idx.val] = n := by
          rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
        rw [hmj] at hmh; exact hheld hmh
      · exact hnodup j idx.val hj8 hlt8 hji _ _ (List.getElem?_eq_getElem hj) hn_get
          (by rw [hmh.1]; decide) hne (hma.trans haddr.symm)
  · have hidx8 : idx.val = s.neighbours.val.length := by omega
    have hnone : s.neighbours.val[idx.val]? = none := List.getElem?_eq_none (by omega)
    have held : fictionet_layer_link.Link.held lm.mem s idx s.now = ok false := by
      rw [held_eq_spec, hnone]
    refine ⟨false, s, { run := ((merge_effect lm.mem s addr link s.now .No announced false s).mpr
                          (.refused ordinary hlen hidx held rfl)),
                        frame := rfl, merge_false := fun _ => ⟨rfl, fun m hm hma hmh => ?_⟩,
                        merge_true := fun h => by cases h }⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hj8 : j < s.neighbours.val.length := hj
    exact hidx_prev j (by omega) _ (List.getElem?_eq_getElem hj) (by rw [hmh.1]; decide) hma

end LinkLayerArp
