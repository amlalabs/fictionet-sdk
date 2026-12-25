import LinkLayer.Effect.Header
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.Learn
import LinkLayer.Lemmas.Arp.Teach
import LinkLayer.Effect.Wanted
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Place
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.StaleWouldFillActive
import LinkLayer.Effect.Constants

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

This file: `held_eq_spec`, `wanted_spec`, `request_header_after_scan_spec`, `learn_insert_spec`, `header_v4_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState LinkLayerReceive

set_option autoImplicit false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

theorem held_eq_spec (s : ArrayLink) (at' : Usize) (now : U64) :
    fictionet_layer_link.Link.held Mem s at' now =
      ok (match s.neighbours.val[at'.val]? with
        | some n => decide (n.kept = .Resolved ∧ now.val < n.until.val)
        | none => false) := by
  unfold fictionet_layer_link.Link.held
  simp only [array_as_ref_eq, Std.bind_ok]
  have hlen8 : s.neighbours.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, s.neighbours.property]
  rw [hlen8]
  by_cases hge : at' ≥ 8#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
    have hnone : s.neighbours.val[at'.val]? = none :=
      List.getElem?_eq_none (by rw [s.neighbours.property]; scalar_tac)
    rw [hnone]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
    have hlt : at'.val < 8 := by
      have : ¬ (at'.val ≥ 8) := fun hc => hge (by scalar_tac)
      omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice, s.neighbours.property]; omega))
    rw [hn, Std.bind_ok]
    have hget : s.neighbours.val[at'.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [nb_len_8]; omega)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    rw [hget]
    cases hk : n.kept <;> simp only [Std.bind_ok, Bool.false_and, Bool.true_and, ok.injEq]
    · simp [hk]
    · simp [hk]
    · simp [hk]
    · simp only [hk, true_and]
      apply decide_eq_decide.mpr
      constructor
      · intro h; scalar_tac
      · intro h; scalar_tac

/-- The row at `at'` of `s` (below 8). -/
private theorem row_read (s : ArrayLink) (at' : Usize) (hlt : at'.val < 8) :
    ∃ n, Slice.index_usize s.neighbours.to_slice at' = ok n ∧ s.neighbours.val[at'.val]? = some n := by
  have hat8 : at'.val < s.neighbours.val.length := by rw [nb_len_8]; exact hlt
  obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, Array.val_to_slice]; exact hlt))
  refine ⟨n, hn, ?_⟩
  rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnv; rw [hnv]

/-- `wanted`'s scan from `at'` answers. -/
private theorem wanted_first (s : ArrayLink) (now : U64) :
    ∀ (k : Nat) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ idx, Loop.LoopFirst 8#usize (WantedSkip Mem s now) (WantedHit Mem s now) 8#usize at' idx := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    exact ⟨8#usize, .none (fun j h1 h2 => by simp at h2; omega)⟩
  | succ k ih =>
    intro at' hk hle
    have hlt : at'.val < 8 := by omega
    obtain ⟨n, read, -⟩ := row_read s at' hlt
    by_cases asks : asksNow n now = true
    · exact ⟨at', .hit (le_refl _) (by simpa using hlt) (fun j h1 h2 => by omega)
        (.hit (mem_nb_ref s.neighbours) read asks)⟩
    · have skip : WantedSkip Mem s now at' := .skip (mem_nb_ref s.neighbours) read (by simpa using asks)
      obtain ⟨at1, inc, at1v⟩ := Loop.loopIndex_next at' 8#usize (by simpa using hlt)
      obtain ⟨idx, rest⟩ := ih at1 (by omega) (by omega)
      refine ⟨idx, ?_⟩
      cases rest with
      | hit h1 h2 hb hh =>
        refine .hit (by omega) h2 (fun j hj1 hj2 => ?_) hh
        by_cases hj : j.val = at'.val
        · rw [UScalar.eq_of_val_eq hj]; exact skip
        · exact hb j (by omega) hj2
      | none hall =>
        refine .none (fun j hj1 hj2 => ?_)
        by_cases hj : j.val = at'.val
        · rw [UScalar.eq_of_val_eq hj]; exact skip
        · exact hall j (by omega) hj2

/-- What `wanted_spec` gives about `idx`. -/
structure WantedSpecPost (s : ArrayLink) (now : U64) (idx : Aeneas.Std.Usize) : Prop where
  run : fictionet_layer_link.Link.wanted Mem s now = ok idx
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 →
      s.addresses_len.val > 0 ∧
      ∃ n, s.neighbours.val[idx.val]? = some n ∧ isPending n.kept ∧ n.want = .Yes ∧ n.sent.val < 3 ∧
        (match n.asked with | .Never => True | .At t => t.val + 1000 ≤ now.val))
  none_ready : (idx.val = 8 →
      s.addresses_len.val = 0 ∨
      (∀ n ∈ s.neighbours.val, isPending n.kept → n.want = .Yes → n.sent.val < 3 →
        ∃ t : U64, n.asked = .At t ∧ now.val < t.val + 1000))

theorem wanted_spec (s : ArrayLink) (now : U64) :
    ∃ idx, WantedSpecPost s now idx := by
  by_cases h0 : s.addresses_len = 0#usize
  · refine ⟨8#usize, { run := (wanted_effect Mem s now _).mpr (.unaddressed (neighbours_len_eq s) h0),
                       idx_le := by scalar_tac, found := fun h => by scalar_tac,
                       none_ready := fun _ => Or.inl (by rw [h0]; rfl) }⟩
  have hpos : s.addresses_len.val > 0 := by
    have : s.addresses_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
    omega
  obtain ⟨idx, first⟩ := wanted_first s now 8 0#usize (by decide) (by decide)
  refine ⟨idx, { run := (wanted_effect Mem s now _).mpr (.scan (neighbours_len_eq s) h0 first),
                 idx_le := ?_, found := fun hlt => ?_, none_ready := fun h8 => ?_ }⟩
  · cases first with
    | hit h1 h2 _ hh => cases hh; simp at h2; omega
    | none => simp
  · cases first with
    | hit h1 h2 hb hh =>
      cases hh with
      | hit asRef read asks =>
        rw [mem_nb_ref] at asRef
        cases Result.ok_injective asRef
        obtain ⟨kept, want, sent, sp⟩ := (asksNow_eq_true _ now).mp asks
        obtain ⟨n', read', get'⟩ := row_read s idx (by simp at h2; omega)
        rw [read] at read'
        cases Result.ok_injective read'
        exact ⟨hpos, _, get', kept, want, sent, (spacedNow_iff _ now).mp sp⟩
    | none => simp at hlt
  · refine Or.inr fun n hn kept want sent => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    have hj8 : j < 8 := by rw [nb_len_8] at hj; exact hj
    have waits : WantedSkip Mem s now ⟨j, by scalar_tac⟩ := by
      cases first with
      | hit h1 h2 hb hh =>
        cases hh with
        | hit => simp at h8 h2; omega
      | none hall => exact hall ⟨j, by scalar_tac⟩ (by simp) (by simp; exact hj8)
    cases waits with
    | skip asRef read notAsks =>
      rw [mem_nb_ref] at asRef
      cases Result.ok_injective asRef
      obtain ⟨n', read', get'⟩ := row_read s ⟨j, by scalar_tac⟩ (by simp; exact hj8)
      rw [read] at read'
      cases Result.ok_injective read'
      have get'' : s.neighbours.val[j]? = some s.neighbours.val[j] := List.getElem?_eq_getElem hj
      change s.neighbours.val[j]? = some _ at get'
      rw [get''] at get'
      cases get'
      cases hasked : s.neighbours.val[j].asked with
      | Never =>
        exfalso
        have : asksNow s.neighbours.val[j] now = true :=
          (asksNow_eq_true _ now).mpr ⟨kept, want, sent, by simp [spacedNow, hasked]⟩
        rw [this] at notAsks; cases notAsks
      | At t =>
        refine ⟨t, rfl, ?_⟩
        by_contra late
        have : asksNow s.neighbours.val[j] now = true :=
          (asksNow_eq_true _ now).mpr ⟨kept, want, sent, by simp [spacedNow, hasked]; omega⟩
        rw [this] at notAsks; cases notAsks

/-- What `request_header_after_scan_spec` gives about `o`, `s'`. -/
structure RequestHeaderAfterScanSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)) (s' : ArrayLink) : Prop where
  run : RequestHeaderScan Mem s s.now o s'
  frame : s' = { s with arp_due := s'.arp_due }
  inv : StateInv c s' q
  header_some : (∀ hd, o = some hd → hd = ⟨MIN_FRAME, (), 0#usize⟩ ∧ s' = s ∧
      ∃ idx, fictionet_layer_link.Link.wanted Mem s s.now = ok idx ∧ idx.val < 8)
  header_none : (o = none →
      (s.now.val < U64.max / 2 → s.now.val < s'.arp_due.val ∨ ExhaustedArpRow s) ∧
      (s'.arp_due.val = U64.max → s.addresses_len.val = 0 ∨
        ∀ n ∈ s.neighbours.val, ¬ (isPending n.kept ∧ n.want = .Yes)))

theorem request_header_after_scan_spec
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ o s', RequestHeaderAfterScanSpecPost c s q o s' := by
  obtain ⟨idx, wanted_post⟩ := wanted_spec s s.now
  have hidx := wanted_post.run
  have hno := wanted_post.none_ready
  have hle := wanted_post.idx_le
  by_cases h8 : idx = 8#usize
  · obtain ⟨due, hdue, hdue0, hduepos⟩ := next_arp_spec s
    have hdue1_bound : s.addresses_len.val > 0 → ∀ n ∈ s.neighbours.val, isPending n.kept →
        n.want = .Yes → due.val ≤ activeAt (whenReady n.asked 1000) :=
      fun hp n hn hku hwy => (hduepos hp).below n hn hku hwy
    have hdue1_gt : s.now.val < U64.max / 2 → s.now.val < due.val ∨ ExhaustedArpRow s := by
      intro hhalf
      by_cases exhausted : ExhaustedArpRow s
      · exact Or.inr exhausted
      left
      by_cases h0 : s.addresses_len.val = 0
      · rw [hdue0 h0]; have := u64_max_nat; omega
      · rcases (hduepos (by omega)).reached with hmax | ⟨n, hn, hku, hwy, heq⟩
        · rw [hmax]; have := u64_max_nat; omega
        · have tries : n.sent.val < 3 := by
            by_contra h
            exact exhausted ⟨n, hn, hku, hwy, by omega⟩
          rw [heq, arpRetryAt]
          rcases hno (by rw [h8]; rfl) with h0' | hall
          · omega
          · obtain ⟨t, ht, htl⟩ := hall n hn hku hwy tries
            have h1 : s.now.val < whenReady n.asked 1000 := by
              rw [ht]; unfold whenReady; dsimp only
              have htle := inv.nb_asked_le n hn t ht
              have := u64_max_nat; omega
            unfold activeAt; have := u64_max_nat; omega
    have hdue1_max : due.val = U64.max → s.addresses_len.val = 0 ∨
        ∀ n ∈ s.neighbours.val, ¬ (isPending n.kept ∧ n.want = .Yes) := by
      intro hmax
      by_cases h0 : s.addresses_len.val = 0
      · exact Or.inl h0
      · refine Or.inr fun n hn ⟨hku, hwy⟩ => ?_
        have hb := (hduepos (by omega)).below n hn hku hwy
        unfold activeAt at hb; have := u64_max_nat; omega
    obtain ⟨fp, free_post⟩ := free_place_spec s s.now
    have hfp := free_post.run
    have hrun : RequestHeaderScan Mem s s.now none { s with arp_due := idleDue due s.now fp 8#usize } :=
      .idle hidx (neighbours_len_eq s) h8 hdue hfp
    by_cases hcond : ((due = core.num.U64.MAX) && (s.now >= beforeNever)) && (fp = 8#usize)
    · have hm1_nat : beforeNever.val = U64.max - 1 := beforeNever_val
      have hdue_max : due.val = U64.max := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rw [hcond.1.1, u64_max_val]
      refine ⟨none, { s with arp_due := beforeNever },
        { run := ?_, frame := rfl, inv := ?_,
          header_some := (fun _ h => by cases h),
          header_none := fun _ => ⟨?_, ?_⟩ }⟩
      · have due_eq : idleDue due s.now fp 8#usize = beforeNever := by unfold idleDue; exact ite_eq_left hcond
        rw [← due_eq]
        exact hrun
      · exact
          (LinkStateFrame.inv_frame inv [.arpDue] []
            (by frame_same)
            (by frame_same)
            (by
              state_frame_rest
              case arpDueBound =>
                exact fun hpos n hn hku hwy => by
                    have hb := hdue1_bound hpos n hn hku hwy
                    unfold activeAt at hb; have := u64_max_nat; omega))
      · intro hhalf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hge : s.now.val ≥ beforeNever.val := by scalar_tac
        rw [hm1_nat] at hge
        have := u64_max_nat; omega
      · intro hne; simp only [hm1_nat] at hne; have := u64_max_nat; omega
    · refine ⟨none, { s with arp_due := due }, { run := ?_, frame := rfl, inv := ?_,
                                                  header_some := (fun _ h => by cases h),
                                                  header_none := fun _ => ⟨hdue1_gt, fun hm => ?_⟩ }⟩
      · have due_eq : idleDue due s.now fp 8#usize = due := by unfold idleDue; exact ite_eq_right hcond
        rw [← due_eq]
        exact hrun
      · exact LinkStateFrame.inv_frame inv [.arpDue] [] (by frame_same) (by frame_same) (by
          state_frame_rest
          case arpDueBound => exact hdue1_bound)
      · exact hdue1_max hm
  · have hlt8 : idx.val < 8 := by
      have : idx.val ≠ 8 := fun e => h8 (UScalar.eq_of_val_eq e)
      omega
    refine ⟨some ⟨MIN_FRAME, (), 0#usize⟩, s, { run := ?_, frame := rfl, inv := inv,
                                                header_some := (fun hd heq => ⟨Option.some.inj heq.symm, rfl, idx, hidx, hlt8⟩),
                                                header_none := (fun h => by cases h) }⟩
    exact .ready hidx (neighbours_len_eq s) h8

theorem learn_insert_spec (s : ArrayLink) (addr : U32) (link : Std.Array U8 6#usize)
    (insert : Insert) (announced : Announced) (adds : insert ≠ .No)
    (ordinary : fictionet_layer_link.Link.arp_group4 Mem s addr = ok false)
    (hnot_held : ∀ n ∈ s.neighbours.val, n.address = addr → ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val))
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
        n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address)
    (hclaims : ArpClaimsDistinct s.neighbours.val s.now)
    (hused : s.neighbours_used.val ≤ 8 ∧
      ∀ j, s.neighbours_used.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n →
        n.kept = .Empty ∧ n.until = 0#u64)
    (hhint : s.neighbour_hint.until ≠ 0#u64 →
      s.neighbour_hint.at.val < s.neighbours_used.val ∧
      ∃ n, s.neighbours.val[s.neighbour_hint.at.val]? = some n ∧
        n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
        n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until) :
    ∃ s', fictionet_layer_link.Link.learn Mem s addr link s.now insert announced = ok (false, s') ∧
      s' = { s with
        neighbours := s'.neighbours
        neighbours_used := s'.neighbours_used
        neighbour_hint := s'.neighbour_hint } ∧
      (s'.neighbours_used.val ≤ 8 ∧
        ∀ j, s'.neighbours_used.val ≤ j → j < 8 → ∀ n, s'.neighbours.val[j]? = some n →
          n.kept = .Empty ∧ n.until = 0#u64) ∧
      (s'.neighbour_hint.until ≠ 0#u64 →
        s'.neighbour_hint.at.val < s'.neighbours_used.val ∧
        ∃ n, s'.neighbours.val[s'.neighbour_hint.at.val]? = some n ∧
          n.kept = .Resolved ∧ n.address = s'.neighbour_hint.address ∧
          n.link = s'.neighbour_hint.link ∧ n.until = s'.neighbour_hint.until) ∧
      ((s'.neighbours = s.neighbours ∧ (∀ n ∈ s.neighbours.val, ArpPlaceClaimed s.now n → n.address ≠ addr)) ∨
        (∃ idx < 8, ∃ old asked origin,
          s.neighbours.val[idx]? = some old ∧
          (old.kept = .Empty ∨ old.address = addr ∨
            ((isPending old.kept → insert = .Yes ∧ old.kept = .Wanted) ∧
              (match old.asked with | .Never => True | .At t => t.val + 1000 ≤ s.now.val))) ∧
          (old.kept = .Empty → old.until.val ≤ s.now.val ∨ old.address = addr) ∧
          (old.address = addr ∧ (old.kept ≠ .Empty ∨ s.now.val < old.until.val) →
            asked = old.asked ∧ origin = old.origin) ∧
          (¬ (old.address = addr ∧ (old.kept ≠ .Empty ∨ s.now.val < old.until.val)) →
            asked = .Never ∧ origin = .Peer ∧
            ∀ m ∈ s.neighbours.val, m.kept ≠ .Empty → m.address ≠ addr) ∧
          s'.neighbours.val = s.neighbours.val.set idx
            (learnedRow addr link (learnUntil s.now s.keep_ms) s.now asked origin) ∧
          (∀ j, idx ≠ j → ∀ n, s.neighbours.val[j]? = some n → ArpPlaceClaimed s.now n → n.address ≠ addr))) := by
  obtain ⟨idx, place_of_post⟩ := place_of_spec s addr hnodup hused hhint
  have hidx := place_of_post.run
  have hidx_le := place_of_post.idx_le
  have hidx_ok := place_of_post.found
  have hidx_prev := place_of_post.none_before
  have hnb8 : s.neighbours.val.length = 8 := nb_len_8 s
  have hlen := neighbours_len_eq s
  have notHeld : fictionet_layer_link.Link.held Mem s idx s.now = ok false := by
    rw [held_eq_spec]
    congr 1
    cases hget : s.neighbours.val[idx.val]? with
    | none => rfl
    | some n =>
      have hlt8 : idx.val < 8 := by
        by_contra hge
        have := List.getElem?_eq_none (l := s.neighbours.val) (i := idx.val) (by rw [hnb8]; omega)
        rw [this] at hget; cases hget
      obtain ⟨n', hn', -, haddr⟩ := hidx_ok hlt8
      rw [hget] at hn'; cases hn'
      simp [hnot_held n (List.mem_of_getElem? hget) haddr]
  -- The write + remember at `at1 < 8`.
  have hwrite : ∀ (at1 : Usize) (asked : When) (origin : Origin), at1.val < 8 →
      ∃ used1 rows' s',
        at1 + 1#usize = ok used1 ∧
        Slice.update s.neighbours.to_slice at1
          (learnedRow addr link (learnUntil s.now s.keep_ms) s.now asked origin) = ok rows' ∧
        Link.remember_neighbour Mem
          { s with
            neighbours := arrayMutBack s.neighbours rows'
            neighbours_used := grownUsed s.neighbours_used used1 } at1 = ok s' ∧
        s' = { s with
          neighbours := s'.neighbours
          neighbours_used := s'.neighbours_used
          neighbour_hint := s'.neighbour_hint } ∧
        s'.neighbours.val = s.neighbours.val.set at1.val
          (learnedRow addr link (learnUntil s.now s.keep_ms) s.now asked origin) ∧
        (s'.neighbours_used.val ≤ 8 ∧
          ∀ j, s'.neighbours_used.val ≤ j → j < 8 → ∀ n, s'.neighbours.val[j]? = some n →
            n.kept = .Empty ∧ n.until = 0#u64) ∧
        (s'.neighbour_hint.until ≠ 0#u64 →
          s'.neighbour_hint.at.val < s'.neighbours_used.val ∧
          ∃ n, s'.neighbours.val[s'.neighbour_hint.at.val]? = some n ∧
            n.kept = .Resolved ∧ n.address = s'.neighbour_hint.address ∧
            n.link = s'.neighbour_hint.link ∧ n.until = s'.neighbour_hint.until) := by
    intro at1 asked origin hat1_lt
    let row := learnedRow addr link (learnUntil s.now s.keep_ms) s.now asked origin
    obtain ⟨used1, hused1, hused1_val⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at1) (y := 1#usize) (by scalar_tac))
    have h1v : (1#usize : Usize).val = 1 := rfl
    have hu1_eq : used1.val = at1.val + 1 := by omega
    have hgu_le : (grownUsed s.neighbours_used used1).val ≤ 8 := by
      unfold grownUsed
      split <;> omega
    have hgu_ge_old : s.neighbours_used.val ≤ (grownUsed s.neighbours_used used1).val := by
      unfold grownUsed
      split
      · rename_i hgt; have : s.neighbours_used.val < used1.val := hgt; omega
      · exact le_refl _
    have hgu_gt_at : at1.val < (grownUsed s.neighbours_used used1).val := by
      unfold grownUsed
      split
      · omega
      · rename_i hle
        have : ¬ (s.neighbours_used.val < used1.val) := hle
        omega
    obtain ⟨rows', write, hrows⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec s.neighbours.to_slice at1 row
        (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hat1_lt))
    have hbuf : rows'.val = s.neighbours.val.set at1.val row := by
      rw [hrows, slice_set_val, Array.val_to_slice]
    have hnb_val : (arrayMutBack s.neighbours rows').val = s.neighbours.val.set at1.val row := by
      rw [arrayMutBack_val s.neighbours rows' (by rw [hbuf, List.length_set, hnb8]; rfl), hbuf]
    let mid : ArrayLink :=
      { s with
        neighbours := arrayMutBack s.neighbours rows'
        neighbours_used := grownUsed s.neighbours_used used1 }
    obtain ⟨nr, hnr, hnr_val⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec mid.neighbours.to_slice at1
        (by simp [Slice.length, Array.val_to_slice, mid.neighbours.property]; exact hat1_lt))
    have hnr_eq : nr = row := by
      have hget : mid.neighbours.val[at1.val]? = some row := by
        show (arrayMutBack s.neighbours rows').val[at1.val]? = some row
        rw [hnb_val, List.getElem?_set_self (by rw [hnb8]; exact hat1_lt)]
      simp only [Array.val_to_slice] at hnr_val
      rw [List.getElem?_eq_getElem (by rw [mid.neighbours.property]; exact hat1_lt)] at hget
      exact hnr_val.trans (Option.some.inj hget)
    subst hnr_eq
    let s' : ArrayLink := { mid with neighbour_hint := hintOf at1 row }
    have hrem : Link.remember_neighbour Mem mid at1 = ok s' :=
      (remember_neighbour_effect Mem mid s' at1).mpr (.ok (mem_nb_ref mid.neighbours) hnr)
    refine ⟨used1, rows', s', hused1, write, hrem, rfl, hnb_val, ⟨hgu_le, ?_⟩, ?_⟩
    · intro j hj_ge hj8 n hn
      have hsu' : s'.neighbours_used = grownUsed s.neighbours_used used1 := rfl
      rw [hsu'] at hj_ge
      have hne_at : at1.val ≠ j := by omega
      change (arrayMutBack s.neighbours rows').val[j]? = some n at hn
      rw [hnb_val, List.getElem?_set_ne hne_at] at hn
      exact hused.2 j (by omega) hj8 n hn
    · intro _
      refine ⟨hgu_gt_at, row, ?_, rfl, rfl, rfl, rfl⟩
      change (arrayMutBack s.neighbours rows').val[at1.val]? = some row
      rw [hnb_val, List.getElem?_set_self (by rw [hnb8]; exact hat1_lt)]
  have asMut : Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours =
      ok (s.neighbours.to_slice, arrayMutBack s.neighbours) := by
    rw [mem_nb_mut, array_as_mut_eq]
  by_cases hlt8 : idx.val < 8
  · have hlt_u : idx < 8#usize := by scalar_tac
    have hne_u : idx ≠ 8#usize := fun e => by rw [e] at hlt8; simp at hlt8
    obtain ⟨old, hold_get, hold_ne, hold_addr⟩ := hidx_ok hlt8
    obtain ⟨n0, hn0, hn0v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice idx (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hlt8))
    have hn0_eq : n0 = old := by
      simp only [Array.val_to_slice] at hn0v
      rw [List.getElem?_eq_getElem (by rw [hnb8]; exact hlt8)] at hold_get
      exact hn0v.trans (Option.some.inj hold_get)
    subst hn0_eq
    obtain ⟨used1, rows', s', hused1, write, hrem, hframe, hnb_val, hused', hhint'⟩ :=
      hwrite idx n0.asked n0.origin hlt8
    refine ⟨s',
      (learn_effect Mem s addr link s.now insert announced false s').mpr
        (.added ordinary hlen hidx notHeld adds (by simp [preferredPlace, hne_u]) (.own hlt_u (mem_nb_ref s.neighbours) hn0) (.own hne_u)
          hne_u hused1 asMut write hrem), hframe, hused', hhint',
      Or.inr ⟨idx.val, hlt8, n0, n0.asked, n0.origin, hold_get, Or.inr (Or.inl hold_addr),
        fun empty => False.elim (hold_ne empty), fun _ => ⟨rfl, rfl⟩,
        fun hc => absurd ⟨hold_addr, Or.inl hold_ne⟩ hc, hnb_val,
        fun j apart row read claim same => hclaims idx.val j apart n0 row hold_get read (.inl hold_ne) claim
          (hold_addr.trans same.symm)⟩⟩
  · have hidx8 : idx = 8#usize := UScalar.eq_of_val_eq (by change idx.val = 8; omega)
    obtain ⟨home, homeRun, homeBound, homeRow, homeFound⟩ := failed4_place_read_at s s.now addr
    have preferred : preferredPlace Mem s s.now addr idx 8#usize = ok home := by
      simpa only [preferredPlace, ite_eq_left hidx8] using homeRun
    rw [hnb8] at homeBound
    by_cases active : home.val < 8
    · have inside : home < 8#usize := active
      have has : home ≠ 8#usize := fun same => by cases same; exact (Nat.lt_irrefl 8) active
      obtain ⟨row, read, at_⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.neighbours.to_slice home (by simpa [Slice.length, Array.val_to_slice, hnb8]))
      have bound : home.val < s.neighbours.val.length := by rwa [hnb8]
      have position : s.neighbours.val[home.val]? = some row := by
        rw [List.getElem?_eq_getElem bound]
        exact congrArg some (by simpa only [Array.val_to_slice] using at_.symm)
      obtain ⟨empty, named, live⟩ := homeRow bound
      have same := (List.getElem?_eq_some_iff.mp position).2
      rw [same] at empty named live
      obtain ⟨used1, rows', s', hused1, write, hrem, frame, written, used', hint'⟩ :=
        hwrite home row.asked row.origin active
      exact ⟨s', (learn_effect Mem s addr link s.now insert announced false s').mpr
        (.added ordinary hlen hidx notHeld adds preferred (.own inside (mem_nb_ref s.neighbours) read)
          (.own has) has hused1 asMut write hrem), frame, used', hint',
        .inr ⟨home.val, active, row, row.asked, row.origin, position, .inl empty, fun _ => .inr named,
          fun _ => ⟨rfl, rfl⟩, fun no => (no ⟨named, .inr live⟩).elim, written,
          fun j apart old read claim same => hclaims home.val j apart row old position read (.inr live) claim
            (named.trans same.symm)⟩⟩
    obtain rfl : home = 8#usize := UScalar.eq_of_val_eq (by change home.val = 8; omega)
    have hall_ne : ∀ m ∈ s.neighbours.val, m.kept ≠ .Empty → m.address ≠ addr := by
      intro m hm hmk
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
      exact hidx_prev j (by rw [hidx8]; exact hj8) _ (List.getElem?_eq_getElem hj) hmk
    have noClaim (row : Neighbour) (member : row ∈ s.neighbours.val)
        (claimed : ArpPlaceClaimed s.now row) : row.address ≠ addr := by
      intro named
      rcases claimed with used | cooling
      · exact hall_ne row member used named
      · by_cases empty : row.kept = .Empty
        · have found := homeFound.mpr ⟨row, member, empty, named, cooling⟩
          rw [hnb8] at found
          exact (Nat.lt_irrefl 8) found
        · exact hall_ne row member empty named
    have picks : LearnPlace Mem s s.now insert 8#usize 8#usize 8#usize ∨ ∃ (at1 : Usize) (old : Neighbour),
        at1.val < 8 ∧ LearnPlace Mem s s.now insert 8#usize 8#usize at1 ∧
        s.neighbours.val[at1.val]? = some old ∧
        (old.kept = .Empty ∨ (isPending old.kept → insert = .Yes ∧ old.kept = .Wanted) ∧
          (match old.asked with | .Never => True | .At t => t.val + 1000 ≤ s.now.val)) ∧
        (old.kept = .Empty → old.until.val ≤ s.now.val) := by
      have gone {n : Neighbour} (unused : Unused n s.now ∨ givesWay n .Peer s.now = true) :
          (n.kept = .Empty ∨ (isPending n.kept → insert = .Yes ∧ n.kept = .Wanted) ∧
            (match n.asked with | .Never => True | .At t => t.val + 1000 ≤ s.now.val)) ∧
          (n.kept = .Empty → n.until.val ≤ s.now.val) := by
        rcases unused with (⟨hk, fresh⟩ | ⟨notWaiting, expired, spaced⟩) | gives
        · exact ⟨.inl hk, fun _ => by rw [fresh]; exact Nat.zero_le _⟩
        · refine ⟨.inr ⟨fun waits => absurd waits notWaiting, ?_⟩, fun _ => expired⟩
          cases asked : n.asked with
          | Never => trivial
          | At t => simpa [asked, LinkEffect.retry_ms_eq] using spaced
        · obtain ⟨resolved, -, spaced⟩ := givesWay_true gives
          exact ⟨.inr ⟨fun waits => (by rw [resolved] at waits; cases waits), (spacedNow_iff _ _).mp spaced⟩,
            fun empty => by rw [resolved] at empty; cases empty⟩
      by_cases yes : insert = .Yes
      · obtain ⟨at1, teach⟩ := place_to_teach_spec s s.now
        have taken : LearnPlace Mem s s.now insert 8#usize 8#usize at1 := .taught rfl yes teach.run
        by_cases low : at1.val < 8
        · obtain ⟨old, hold_get, unused | ⟨-, may | ⟨gives, -⟩⟩⟩ := teach.found low
          · exact .inr ⟨at1, old, low, taken, hold_get, gone (.inl unused)⟩
          · exact .inr ⟨at1, old, low, taken, hold_get, .inr ⟨fun _ => ⟨yes, may.1⟩, (spacedNow_iff _ _).mp may.2⟩,
              fun empty => by rw [may.1] at empty; cases empty⟩
          · exact .inr ⟨at1, old, low, taken, hold_get, gone (.inr gives)⟩
        · obtain rfl : at1 = 8#usize := UScalar.eq_of_val_eq (by
            have := teach.le
            change at1.val = 8
            omega)
          exact .inl taken
      · obtain ⟨fp, place_post⟩ := place_for_spec s s.now .Peer
        have taken : LearnPlace Mem s s.now insert 8#usize 8#usize fp := .peer rfl yes place_post.run
        by_cases low : fp.val < 8
        · obtain ⟨old, hold_get, unused | gives | ⟨ours, -⟩⟩ := place_post.found low
          · exact .inr ⟨fp, old, low, taken, hold_get, gone (.inl unused)⟩
          · exact .inr ⟨fp, old, low, taken, hold_get, gone (.inr gives)⟩
          · cases ours
        · obtain rfl : fp = 8#usize := UScalar.eq_of_val_eq (by
            have := place_post.le
            change fp.val = 8
            omega)
          exact .inl taken
    rcases picks with none_ | ⟨at1, old, low, taken, hold_get, goes, cooled⟩
    · exact ⟨s, (learn_effect Mem s addr link s.now insert announced false _).mpr
          (.full ordinary hlen hidx notHeld adds preferred (.none (by decide)) none_),
        rfl, hused, hhint, Or.inl ⟨rfl, noClaim⟩⟩
    · obtain ⟨used1, rows', s', hused1, write, hrem, hframe, hnb_val, hused', hhint'⟩ :=
        hwrite at1 .Never .Peer low
      exact ⟨s',
        (learn_effect Mem s addr link s.now insert announced false s').mpr
          (.added ordinary hlen hidx notHeld adds preferred (.none (by decide)) taken
            (fun eq => by rw [eq] at low; exact absurd low (by decide)) hused1 asMut write hrem),
        hframe, hused', hhint',
        Or.inr ⟨at1.val, low, old, .Never, .Peer, hold_get, goes.imp id Or.inr, fun empty => .inl (cooled empty),
          fun ⟨same, own⟩ => by
            rcases own with used | live
            · exact (hall_ne old (List.mem_of_getElem? hold_get) used same).elim
            · by_cases empty : old.kept = .Empty
              · exact (Nat.not_lt_of_ge (cooled empty) live).elim
              · exact (hall_ne old (List.mem_of_getElem? hold_get) empty same).elim,
          fun _ => ⟨rfl, rfl, hall_ne⟩, hnb_val,
          fun _ _ row read claim => noClaim row (List.mem_of_getElem? read) claim⟩⟩

theorem destination_v4_none_group_spec (s : ArrayLink) (a : Std.Array U8 4#usize)
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
        n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address)
    (hused : s.neighbours_used.val ≤ 8 ∧
      ∀ j, s.neighbours_used.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n →
        n.kept = .Empty ∧ n.until = 0#u64)
    (hhint : s.neighbour_hint.until ≠ 0#u64 →
      s.neighbour_hint.at.val < s.neighbours_used.val ∧
      ∃ n, s.neighbours.val[s.neighbour_hint.at.val]? = some n ∧
        n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
        n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until)
    (hnone : fictionet_layer_link.Link.destination Mem s (.V4 a) = ok none) :
    a.val.map _root_.Link.ofWire ≠ [255, 255, 255, 255] ∧
    _root_.Link.byteAt (a.val.map _root_.Link.ofWire) 0 / 16 ≠ 14 ∧
    fictionet_layer_link.Link.arp_group4 Mem s (core.num.U32.from_be_bytes a) = ok false ∧
    (∀ n ∈ s.neighbours.val, n.address = core.num.U32.from_be_bytes a →
      ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val)) := by
  have ha4 : a.val.length = 4 := a.property
  obtain ⟨b0, b1, b2, b3, hb⟩ : ∃ b0 b1 b2 b3 : U8, a.val = [b0, b1, b2, b3] := by
    match h : a.val, ha4 with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  have hnb8 : s.neighbours.val.length = 8 := nb_len_8 s
  let address := core.num.U32.from_be_bytes a
  unfold fictionet_layer_link.Link.destination at hnone
  obtain ⟨⟨o, slot⟩, eslot, ho⟩ := Library.bind_ok_inv hnone
  simp only [Std.uncurry_apply_pair, ok.injEq] at ho
  subst ho
  by_cases linkLocal : core.num.U32.from_be_bytes a = LINK_LOCAL_BROADCAST
  · rw [LinkEffect.destination_slot_link_local Mem s a linkLocal, ok.injEq, Prod.mk.injEq] at eslot
    cases eslot.1
  unfold fictionet_layer_link.Link.destination_slot at eslot
  simp only [lift, Std.bind_ok] at eslot
  rw [ite_eq_right linkLocal] at eslot
  obtain ⟨oc, eoc, eslot⟩ := Library.bind_ok_inv eslot
  cases oc with
  | some _ => simp only [ok.injEq, Prod.mk.injEq] at eslot; cases eslot.1
  | none =>
  by_cases hmax : address = core.num.U32.MAX
  · rw [ite_eq_left hmax] at eslot; simp only [ok.injEq, Prod.mk.injEq] at eslot; cases eslot.1
  rw [ite_eq_right hmax] at eslot
  obtain ⟨i0, hi0, hi0v⟩ := LinkStationSend.ok_of_spec (Std.Array.index_usize_spec a 0#usize (by scalar_tac))
  have hb0 : i0 = b0 := by simpa [hb] using hi0v
  subst hb0
  obtain ⟨sh4, hsh4, hsh4v, _⟩ := LinkStationSend.ok_of_spec
    (U8.ShiftRight_IScalar_spec i0 4#i32 (by decide) (by decide))
  rw [hi0, Std.bind_ok, hsh4, Std.bind_ok] at eslot
  by_cases hmc : sh4 = 14#u8
  · rw [ite_eq_left hmc] at eslot
    obtain ⟨i1, hi1, eslot⟩ := Library.bind_ok_inv eslot
    obtain ⟨i2, hi2, eslot⟩ := Library.bind_ok_inv eslot
    obtain ⟨i4, hi4, eslot⟩ := Library.bind_ok_inv eslot
    rw [ok.injEq, Prod.mk.injEq] at eslot; cases eslot.1
  rw [ite_eq_right hmc] at eslot
  obtain ⟨os, eos, eslot⟩ := Library.bind_ok_inv eslot
  cases os with
  | some p =>
    obtain ⟨_, _⟩ := p
    simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at eslot
    cases eslot.1
  | none =>
  obtain ⟨i3, hi3, hi3v⟩ := LinkStationSend.ok_of_spec (Std.Array.index_usize_spec a 3#usize (by scalar_tac))
  have hb3 : i3 = b3 := by simpa [hb] using hi3v
  subst hb3
  rw [hi3, Std.bind_ok] at eslot
  have asBytes : bytes4 address = a.val.map _root_.Link.ofWire := bytes4_from_be_bytes a
  have notLimited : a.val.map _root_.Link.ofWire ≠ [255, 255, 255, 255] := by
    intro heq
    apply hmax
    apply bytes4_inj
    rw [asBytes, heq]
    decide
  have notMulticast : _root_.Link.byteAt (a.val.map _root_.Link.ofWire) 0 / 16 ≠ 14 := by
    intro h14
    apply hmc
    apply UScalar.eq_of_val_eq
    rw [hsh4v, Nat.shiftRight_eq_div_pow]
    simpa [hb, _root_.Link.byteAt] using h14
  refine ⟨notLimited, notMulticast, ?_, ?_⟩
  · have bounded : address.val < 2 ^ 32 := by
      have bound := address.hBounds
      simpa [UScalarTy.numBits] using bound
    have high : _root_.Link.byteAt (bytes4 address) 0 / 16 = address.val / 2 ^ 28 := by
      simp [bytes4, Wire.beBytes, _root_.Link.byteAt, Wire.byte_val]
      omega
    have lowByte : i3.val = address.val % 256 := by
      have h := congrArg (fun xs : _root_.Link.Bytes => (_root_.Link.byteAt xs 3)) asBytes
      simp [bytes4, Wire.beBytes, _root_.Link.byteAt, Wire.byte_val, hb] at h
      exact h.symm
    have low : (address &&& 3#u32) = 3#u32 → i3 &&& 3#u8 = 3#u8 := by
      intro mask
      have valMask := congrArg UScalar.val mask
      rw [UScalar.val_and, show (3#u32).val = 2 ^ 2 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod] at valMask
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, show (3#u8).val = 2 ^ 2 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, lowByte]
      omega
    obtain ⟨group, read, groupOf⟩ :=
      LinkStationSend.ok_of_spec (LinkStationSend.arp_group4_spec Mem s s.ipv4_broadcasts.to_slice rfl address)
    change fictionet_layer_link.Link.arp_group4 Mem s address = ok false
    rw [read]
    cases group with
    | false => rfl
    | true =>
      rcases groupOf.mp rfl with multi | limited | ⟨mask, listed⟩
      · exact False.elim (notMulticast (by rw [← asBytes, high, multi]))
      · exact False.elim (hmax limited)
      · have test : i3 &&& 3#u8 = 3#u8 := low mask
        obtain ⟨directed, broadcastRead, broadcastOf⟩ :=
          LinkStationSend.ok_of_spec
            (LinkStationSend.broadcast4_spec Mem s s.ipv4_broadcasts.to_slice rfl address)
        have directedTrue : directed = true := broadcastOf.mpr (.inr ⟨mask, listed⟩)
        subst directed
        change fictionet_layer_link.Link.broadcast4 Mem s address = ok true at broadcastRead
        simp [test, address, broadcastRead, Std.bind_ok] at eslot
  · unfold fictionet_layer_link.Link.lookup_slot at eos
    obtain ⟨idx, place_of_post⟩ := place_of_spec s address hnodup hused hhint
    have hidx := place_of_post.run
    have hidx_le := place_of_post.idx_le
    have hidx_ok := place_of_post.found
    have hidx_prev := place_of_post.none_before
    rw [hidx, Std.bind_ok, held_eq_spec, Std.bind_ok] at eos
    intro n hn haddr ⟨hmr, hmu⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
    by_cases hlt8 : idx.val < 8
    · obtain ⟨n0, hn0_get, hn0_ne, hn0_addr⟩ := hidx_ok hlt8
      rw [hn0_get] at eos
      by_cases hji : j = idx.val
      · subst hji
        have hmj : s.neighbours.val[idx.val] = n0 := by
          rw [List.getElem?_eq_getElem hj] at hn0_get; exact Option.some.inj hn0_get
        rw [hmj] at hmr hmu
        simp only [hmr, hmu, and_self, decide_true, ↓reduceIte, array_as_ref_eq, Std.bind_ok] at eos
        obtain ⟨x, hx, -⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s.neighbours.to_slice idx (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hlt8))
        rw [hx, Std.bind_ok, ok.injEq] at eos; cases eos
      · exact hnodup j idx.val hj8 hlt8 hji _ _ (List.getElem?_eq_getElem hj) hn0_get
          (by rw [hmr]; decide) hn0_ne (haddr.trans hn0_addr.symm)
    · exact hidx_prev j (by omega) _ (List.getElem?_eq_getElem hj) (by rw [hmr]; decide) haddr

theorem destination_v4_none_spec (s : ArrayLink) (a : Std.Array U8 4#usize)
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
        n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address)
    (hused : s.neighbours_used.val ≤ 8 ∧
      ∀ j, s.neighbours_used.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n →
        n.kept = .Empty ∧ n.until = 0#u64)
    (hhint : s.neighbour_hint.until ≠ 0#u64 →
      s.neighbour_hint.at.val < s.neighbours_used.val ∧
      ∃ n, s.neighbours.val[s.neighbour_hint.at.val]? = some n ∧
        n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
        n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until)
    (hnone : fictionet_layer_link.Link.destination Mem s (.V4 a) = ok none) :
    a.val.map _root_.Link.ofWire ≠ [255, 255, 255, 255] ∧
    _root_.Link.byteAt (a.val.map _root_.Link.ofWire) 0 / 16 ≠ 14 ∧
    (∀ n ∈ s.neighbours.val, n.address = core.num.U32.from_be_bytes a →
      ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val)) := by
  obtain ⟨limited, multicast, -, held⟩ := destination_v4_none_group_spec s a hnodup hused hhint hnone
  exact ⟨limited, multicast, held⟩

/-- What `header_v4_spec` gives about `o`. -/
structure HeaderV4SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 4#usize) (o : fictionet_core.layer.Sending fictionet_interface_frames.Device fictionet_interface_datagrams.SendRefusal) : Prop where
  run : LinkEffect.headerAnswer Mem s rq = ok o
  now_case : (∀ hd, o = .Now hd → hd = ⟨HEADER, (), MIN_FRAME⟩ ∧
      ∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length → out.length - hd.len.val = rq.bytes.val →
        ∃ s' out' q_step,
          fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = ok (s', out') ∧
          s' = { s with neighbour_hint := s'.neighbour_hint } ∧
          StateInv c s' q_step ∧
          out'.length = out.length ∧
          out'.val.drop 14 = out.val.drop 14 ∧
          _root_.Link.Calls.Step c q
            (.station (.send ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
              ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0))) q_step ∧
          q_step = q)
  later_case : (o = .Later →
      s.addresses_len.val > 0 ∧
      core.num.U32.from_be_bytes a ≠ core.num.U32.MAX ∧
      (core.num.U32.from_be_bytes a).val / 2 ^ 28 ≠ 14 ∧
      ∀ n ∈ s.neighbours.val, n.address = core.num.U32.from_be_bytes a →
        ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val))
  never_case : (∀ f, o = .Never f →
      ∃ es q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (es.flatMap (_root_.Link.Calls.rfc c).below) = [] ∧
        (es.flatMap (_root_.Link.Calls.rfc c).above) = [.sendRequest (a.val.map _root_.Link.ofWire) rq.bytes.val] ∧
        (es.flatMap (_root_.Link.Calls.rfc c).up) = [.sendRefused (readSendRefusal f)] ∧
        (es.flatMap (_root_.Link.Calls.rfc c).down) = [] ∧
        (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
        StateInv c s q')

theorem header_v4_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 4#usize)
    (hhop : rq.next_hop = .V4 a) :
    ∃ o, HeaderV4SpecPost c s q rq a o := by
  have ha4 : a.val.length = 4 := a.property
  have hused_le : s.neighbours_used.val ≤ s.neighbours.to_slice.length := by
    simp only [Slice.length, Array.val_to_slice, s.neighbours.property]
    exact inv.nb_used_bound.1
  have hhint_ok : s.neighbour_hint.until ≠ 0#u64 →
      ∃ n, s.neighbours.to_slice.val[s.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s.neighbour_hint.address ∧ n.link = s.neighbour_hint.link ∧
        n.until = s.neighbour_hint.until := by
    intro hnz
    obtain ⟨_, n, hget, hres, hna, hnl, hnu⟩ := inv.nb_hint_valid hnz
    exact ⟨n, by simpa [Array.val_to_slice] using hget, hres, hna, hnl, hnu⟩
  have hnot_dis : ¬ LinkEffect.v6DisabledHop s rq.next_hop := by
    rintro ⟨⟨_, h⟩, _⟩; rw [hhop] at h; cases h
  have ofRun := fun o => (LinkEffect.header_effect Mem s rq o).mpr
  obtain ⟨r, er, hr⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.destination_v4_spec Mem s s.neighbours.to_slice (by simp [array_as_ref_eq])
      s.ipv4_broadcasts.to_slice rfl hused_le hhint_ok a)
  by_cases hbig : rq.bytes > s.device_mtu
  · refine ⟨.Never (.TooLarge (LinkEffect.sendMtu s rq.next_hop)), ?_⟩
    refine { run := ofRun _ (.tooLarge hnot_dis (by rw [hhop]; exact hbig))
             now_case := fun _ h => by cases h
             later_case := fun h => by cases h
             never_case := fun f hf => ?_ }
    cases hf
    have hgt : c.deviceMtu < rq.bytes.val := by
      rw [inv.device_mtu_eq]; scalar_tac
    have href : _root_.Link.Calls.SendRefusable c q (a.val.map _root_.Link.ofWire) rq.bytes.val .tooLarge :=
      Or.inl ⟨rfl, Or.inl ⟨by simp [ha4], hgt⟩⟩
    have hstep : _root_.Link.Calls.Step c q (.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val .tooLarge) q :=
      ⟨href, rfl⟩
    exact ⟨[.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val .tooLarge], q,
      show Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([] ++ [_]) q from .snoc (.nil rfl) hstep,
      rfl, rfl, rfl, rfl, fun e he => by simp at he; subst he; exact Or.inl rfl, inv⟩
  · have within : ¬ rq.bytes > LinkEffect.sendMtu s rq.next_hop := by rw [hhop]; exact hbig
    have hle_mtu : rq.bytes.val ≤ s.device_mtu.val := by
      have : ¬ (rq.bytes.val > s.device_mtu.val) := fun hc => hbig (by scalar_tac)
      omega
    cases r with
    | some dst =>
      have hans : LinkEffect.headerAnswer Mem s rq =
          ok (.Now ⟨HEADER, (), MIN_FRAME⟩) :=
        ofRun _ (.v4 within inv.medium hhop (.resolved er (LinkEffect.stale_v4 Mem s a)))
      refine ⟨.Now ⟨HEADER, (), MIN_FRAME⟩, { run := hans, now_case := (fun hd hhd => ?_),
                                              later_case := (fun h => by cases h),
                                              never_case := (fun _ h => by cases h) }⟩
      cases hhd
      refine ⟨rfl, fun now out hroom hsz => ?_⟩
      have hfits : out.length ≤ s.device_mtu.val + 14 := by simp [LinkEffect.header_eq, Slice.length] at hroom hsz ⊢; omega
      have hind : (s.address.val.getD 0 0#u8).val % 2 = 0 := by
        have h1 : _root_.Link.Eth.isGroup (macOf s.address) = false := by
          rw [← inv.station_mac]; exact c.station.recog.station_individual
        have h0 : (macOf s.address)[0] = _root_.Link.ofWire (s.address.val.getD 0 0#u8) := by
          simp [macOf]
        unfold _root_.Link.Eth.isGroup at h1
        rw [h0] at h1
        change ((_root_.Link.ofWire (s.address.val.getD 0 0#u8)).toNat % 2 == 1) = false at h1
        rw [LinkStationSend.ofWire_toNat] at h1
        simp only [beq_eq_false_iff_ne] at h1
        omega
      have hcache : ∀ n ∈ s.neighbours.to_slice.val, n.kept = .Resolved → s.now.val < n.until.val →
          ∀ b : Std.Array U8 4#usize, core.num.U32.from_be_bytes b = n.address →
            (⟨_root_.Link.Eth.etherTypeIPv4, b.val.map _root_.Link.ofWire, n.link.val.map _root_.Link.ofWire⟩ : _root_.Link.Arp.Entry) ∈ q.arp.fresh c.station.timeout := by
        intro n hn hmr hmu b hb
        rw [Array.val_to_slice] at hn
        obtain ⟨t0, t0_held⟩ := inv.nb_resolved_in_table n hn hmr hmu
        rw [_root_.Link.Station.State.fresh, List.mem_map]
        refine ⟨(⟨0x0800, bytes4 n.address, n.link.val.map _root_.Link.ofWire⟩, t0),
          List.mem_filter.mpr ⟨t0_held.mem, ?_⟩, ?_⟩
        · have h1 : n.until.val ≤ t0 + s.keep_ms.val := t0_held.until_eq ▸ min_le_right _ _
          rw [inv.clock_eq, inv.station_timeout]
          exact decide_eq_true (by omega)
        · rw [← hb, bytes4_from_be_bytes]; rfl
      obtain ⟨s', out', hwrap, hframe, -, -, hlen', hdrop', hsends⟩ :=
        LinkStationSend.wrap_sends_up_to Mem s s.neighbours.to_slice (by simp [array_as_ref_eq])
          s.ipv4_broadcasts.to_slice rfl
          now rq a out (q.station c).st (q.arp.fresh c.station.timeout) ⟨HEADER, (), MIN_FRAME⟩
          inv.medium hhop hans hroom hfits inv.station_hrd inv.station_hw hind hcache hhint_ok
      obtain ⟨o_d, s_d, edfs, er_d, hframe_d, hhint_d, _⟩ :=
        LinkStationSend.destination_for_send_v4_spec Mem s s.neighbours.to_slice
          (by simp [array_as_ref_eq]) s.ipv4_broadcasts.to_slice rfl hused_le hhint_ok a
      have hs'_eq_d : s' = s_d := by
        rw [er] at er_d
        obtain rfl := Result.ok_injective er_d
        have hwr := hwrap
        rw [LinkStationSend.wrap_eth Mem s now rq out a inv.medium hhop, edfs, Std.bind_ok] at hwr
        simp only [Std.uncurry_apply_pair] at hwr
        unfold Link.wrap_resolved at hwr
        rw [Machines.call_time_eq] at hwr
        have hsd_med : s_d.medium = .Ethernet := by rw [hframe_d]; exact inv.medium
        rw [hsd_med] at hwr
        simp only [Std.bind_ok, hhop] at hwr
        obtain ⟨_, -, hwr⟩ := Library.bind_ok_inv hwr
        obtain ⟨_, -, hwr⟩ := Library.bind_ok_inv hwr
        rw [ok.injEq, Prod.mk.injEq] at hwr
        have hsd_eth : { s_d with medium := .Ethernet } = s_d := by
          cases s_d; simp only at hsd_med; subst hsd_med; rfl
        rw [← hwr.1, hsd_eth]
      have hhint' : s'.neighbour_hint.until ≠ 0#u64 →
          ∃ n, s.neighbours.to_slice.val[s'.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
            n.address = s'.neighbour_hint.address ∧ n.link = s'.neighbour_hint.link ∧
            n.until = s'.neighbour_hint.until := by
        rw [hs'_eq_d]; exact hhint_d
      have hinv' : StateInv c s' q :=
        LinkStateFrame.inv_frame inv [.neighbourHint] [] (by frame_same [hframe]) (by frame_same) (by
          state_frame_rest
          case nbHintValid =>
            intro hnz
            obtain ⟨n, hget, hres, hna, hnl, hnu⟩ := hhint' hnz
            rw [Array.val_to_slice] at hget
            have hat8 : s'.neighbour_hint.at.val < 8 := by
              have hlt := List.getElem?_eq_some_iff.mp hget
              obtain ⟨hlt, -⟩ := hlt
              rwa [s.neighbours.property] at hlt
            have hsu : s'.neighbours_used = s.neighbours_used := by rw [hframe]
            have hat_lt : s'.neighbour_hint.at.val < s'.neighbours_used.val := by
              rw [hsu]
              by_contra hge
              have hempty := (inv.nb_used_bound.2 s'.neighbour_hint.at.val (by omega) hat8 n hget).1
              rw [hres] at hempty; cases hempty
            refine ⟨hat_lt, n, ?_, hres, hna, hnl, hnu⟩
            have hnb : s'.neighbours = s.neighbours := by rw [hframe]
            rw [hnb]; exact hget)
      have sends : _root_.Link.Eth.SendsIpv4UpTo c.station.deviceMtu (q.station c).st (q.arp.fresh c.station.timeout)
          ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
          (.frame ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0))
          (q.station c).isIpv4Broadcast := by
        rw [inv.station_device_mtu_eq]
        obtain ⟨ethernet, dst, src, source, destination, encoded⟩ := hsends
        refine ⟨ethernet, dst, src, source, ?_, by simpa [LinkEffect.min_frame_eq] using encoded⟩
        rcases destination with resolved | ⟨broadcast, mac⟩ | multicast
        · exact Or.inl resolved
        · exact Or.inr (Or.inl ⟨stationBroadcast4 inv.station_broadcasts broadcast, mac⟩)
        · exact Or.inr (Or.inr multicast)
      refine ⟨s', out', q, hwrap, hframe, hinv', hlen', hdrop', ?_, rfl⟩
      refine LinkStep.station_iff.mpr ⟨q.arp, q.nd.missedDeadline, { station := ⟨sends, rfl⟩, missed := rfl, next := rfl, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv.bareIp_false }⟩
    | none =>
      have hbytes_a : bytes4 (core.num.U32.from_be_bytes a) = a.val.map _root_.Link.ofWire := bytes4_from_be_bytes a
      obtain ⟨hne_bc_arr, hne_mc_arr, hnot_held⟩ :=
        destination_v4_none_spec s a inv.nb_nodup inv.nb_used_bound inv.nb_hint_valid er
      obtain ⟨failed, failedRead, reflects⟩ := resolution_failed4_read s a
      cases failed with
      | true =>
        have live := reflects.mp rfl
        refine ⟨.Never .LocalNetwork, { run := ofRun _ (.v4 within inv.medium hhop (.failed er failedRead)),
                                        now_case := (fun _ h => by cases h),
                                        later_case := (fun h => by cases h), never_case := fun f hf => ?_ }⟩
        cases hf
        obtain ⟨es, q', refusal⟩ :=
          header4_network_refusal inv rq a hne_bc_arr hne_mc_arr hnot_held (.inl live)
        exact ⟨es, q', refusal.runs, refusal.below_out, refusal.above_out, refusal.up_out,
          refusal.down_out, refusal.time_ok, refusal.inv⟩
      | false =>
      by_cases h0 : s.addresses_len = 0#usize
      · refine ⟨.Never .LocalNetwork, { run := (ofRun _ (.v4 within inv.medium hhop
                                          (.unaddressed er failedRead h0))),
                                        now_case := (fun _ h => by cases h),
                                        later_case := (fun h => by cases h), never_case := fun f hf => ?_ }⟩
        cases hf
        obtain ⟨es, q', refusal⟩ :=
          header4_network_refusal inv rq a hne_bc_arr hne_mc_arr hnot_held (.inr h0)
        exact ⟨es, q', refusal.runs, refusal.below_out, refusal.above_out, refusal.up_out,
          refusal.down_out, refusal.time_ok, refusal.inv⟩
      · have hpos : s.addresses_len.val > 0 := by
          have : s.addresses_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
          omega
        refine ⟨.Later, { run := ofRun _ (.v4 within inv.medium hhop (.waiting er failedRead h0)),
                          now_case := (fun _ h => by cases h), later_case := fun _ => ?_,
                          never_case := (fun _ h => by cases h) }⟩
        refine ⟨hpos, ?_, ?_, hnot_held⟩
        · intro heq; apply hne_bc_arr; rw [← hbytes_a, heq]; decide
        · intro h14; apply hne_mc_arr
          rw [← hbytes_a]
          have ha_lt : (core.num.U32.from_be_bytes a).val < 2 ^ 32 := by
            have := (core.num.U32.from_be_bytes a).hBounds; simp [UScalarTy.numBits] at this; exact this
          have hdiv : (core.num.U32.from_be_bytes a).val / 256 ^ 3 < 256 := by omega
          simp only [_root_.Link.byteAt, bytes4, Wire.beBytes, List.map_cons, List.getD_cons_zero]
          change (Wire.byte ((core.num.U32.from_be_bytes a).val / 256 ^ 3)).val / 16 = 14
          rw [Wire.byte_val, Nat.mod_eq_of_lt hdiv]; omega

end LinkLayerArp
