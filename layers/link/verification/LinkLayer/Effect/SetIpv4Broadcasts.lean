import FictionetLayerLink
import Library
import LinkLayer.Effect.Emptied
import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Effect.TrimNeighbours
import LinkLayer.Effect.Spaced
import LinkLayer.Lemmas.StationSend

/-! # `Link::set_ipv4_broadcasts`, the one place proofs read it

Effect relation characterizing the broadcast-copy loop, neighbour-clearing loop
(including `forget_neighbour_hint`), trailing-empty `trim_neighbours`, and
`next_arp` recomputation performed by `Link.set_ipv4_broadcasts`. Also
includes capacity and shortening-tail theorems for `Link.set_ipv4_broadcasts`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Copy-loop postcondition for `Link.set_ipv4_broadcasts_loop0`. -/
theorem set_ipv4_broadcasts_loop0_spec (cap : Usize) (broadcasts places : Slice U32) (at_ : Usize) :
    ∃ places1 finalAt,
      Link.set_ipv4_broadcasts_loop0 cap broadcasts places at_ = ok (places1, finalAt) ∧
      places1.val.length = places.val.length ∧
      finalAt.val = max at_.val (min broadcasts.val.length (min cap.val places.val.length)) ∧
      (∀ j, j < at_.val → places1.val[j]? = places.val[j]?) ∧
      (∀ j, at_.val ≤ j → j < finalAt.val → places1.val[j]? = broadcasts.val[j]?) ∧
      (∀ j, finalAt.val ≤ j → places1.val[j]? = places.val[j]?) := by
  have hbl := Slice.len_val broadcasts
  have hpl := Slice.len_val places
  generalize hf : min broadcasts.val.length (min cap.val places.val.length) - at_.val = fuel
  induction fuel generalizing places at_ with
  | zero =>
    rw [Link.set_ipv4_broadcasts_loop0.eq_1]
    have hge : ¬ (((at_ < Slice.len broadcasts) && (at_ < cap)) && (at_ < Slice.len places)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      intro ⟨⟨h1, h2⟩, h3⟩
      have : at_.val < broadcasts.val.length := by simpa [hbl] using (h1 : at_.val < (Slice.len broadcasts).val)
      have : at_.val < cap.val := h2
      have : at_.val < places.val.length := by simpa [hpl] using (h3 : at_.val < (Slice.len places).val)
      omega
    rw [ite_eq_right hge]
    refine ⟨places, at_, rfl, rfl, by omega, fun _ _ => rfl, fun j h1 h2 => by omega, fun _ _ => rfl⟩
  | succ fuel ih =>
    rw [Link.set_ipv4_broadcasts_loop0.eq_1]
    have hlt1 : at_.val < broadcasts.val.length := by omega
    have hlt2 : at_.val < cap.val := by omega
    have hlt3 : at_.val < places.val.length := by omega
    have hcond : (((at_ < Slice.len broadcasts) && (at_ < cap)) && (at_ < Slice.len places)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by simpa [hbl] using hlt1, hlt2⟩, by simpa [hpl] using hlt3⟩
    simp only [hcond, ↓reduceIte]
    obtain ⟨v, hv, hvEq⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec broadcasts at_ hlt1)
    obtain ⟨s1, hs1, hs1Eq⟩ := LinkStationSend.ok_of_spec (Slice.update_spec places at_ v hlt3)
    obtain ⟨at1, hat1, hat1Val⟩ := LinkStationSend.ok_of_spec
      (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have hs1Val : s1.val = places.val.set at_.val v := by rw [hs1Eq]; simp [Slice.set, Slice.setAtNat]
    have hs1Len : s1.val.length = places.val.length := by rw [hs1Val, List.length_set]
    have hpl1 : (Slice.len s1).val = s1.val.length := Slice.len_val s1
    have htail : min broadcasts.val.length (min cap.val s1.val.length) - at1.val = fuel := by
      rw [hs1Len]; scalar_tac
    obtain ⟨places1, finalAt, hrec, hlen, hfin, hpre, hmid, hpost⟩ := ih s1 at1 hpl1 htail
    rw [hv, Std.bind_ok, hs1, Std.bind_ok, hat1, Std.bind_ok, hrec]
    refine ⟨places1, finalAt, rfl, hlen.trans hs1Len, ?_, ?_, ?_, ?_⟩
    · rw [hfin, hs1Len]; scalar_tac
    · intro j hj
      rw [hpre j (by scalar_tac), hs1Val, List.getElem?_set_ne (by omega)]
    · intro j hj1 hj2
      by_cases heq : j = at_.val
      · subst heq
        rw [hpre at_.val (by scalar_tac), hs1Val, List.getElem?_set_self hlt3,
          List.getElem?_eq_getElem hlt1, hvEq]
      · exact hmid j (by scalar_tac) hj2
    · intro j hj
      rw [hpost j hj, hs1Val, List.getElem?_set_ne (by
        have : at_.val < finalAt.val := by rw [hfin, hs1Len]; scalar_tac
        omega)]

/-- Pack a `Link` into the 25-tuple returned by `Link.set_ipv4_broadcasts_loop1`. -/
private def packLink {M A N O N6 R6 D6 Ow OU : Type _} (s : Link M A N O N6 R6 D6 Ow OU) :=
  (s.medium, s.receive_limit, s.device_mtu, s.address, s.addresses, s.addresses_len,
    s.ipv4_broadcasts, s.broadcasts_capacity, s.broadcasts_len, s.neighbours, s.neighbours_used,
    s.neighbour_hint, s.keep_ms, s.unreachable_ms, s.resolution_serial, s.nd, s.owed, s.owed_start, s.owed_len,
    s.owed_up, s.owed_up_start, s.owed_up_len, s.upward_notices, s.now, s.due, s.arp_due, s.deferred, s.last_deferral, s.prior_deferral)

/-- What the call writes over a row whose address became a broadcast: an empty
row (`emptiedRow`), or while the row's last request is less than a second old the row itself, out of
date at `now` and no longer asked for. -/
def clearedRow (row : Neighbour) (now : U64) : Neighbour :=
  if spacedNow row.asked now then emptiedRow row
  else { row with kept := .Resolved, «until» := now, want := .No }

/-- The two forms of `clearedRow`. -/
theorem clearedRow_cases (row : Neighbour) (now : U64) :
    clearedRow row now = emptiedRow row ∧ (∀ t : U64, row.asked = .At t → t.val + 1000 ≤ now.val) ∨
    clearedRow row now = { row with kept := .Resolved, «until» := now, want := .No } ∧
      ∃ t : U64, row.asked = .At t ∧ now.val < t.val + 1000 := by
  unfold clearedRow
  cases asked : row.asked with
  | Never => left; simp [spacedNow]
  | At t =>
    by_cases late : t.val + 1000 ≤ now.val
    · left; simp [spacedNow, late]
    · right; simp [spacedNow, late]; omega

/-- What a visit of the row `at_` does first: a failure of an address that became a broadcast is
forgotten. -/
inductive FailureForgotten
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (cur : Link M A N O N6 R6 D6 Ow OU) (at_ : Usize) : Link M A N O N6 R6 D6 Ow OU → Prop
  | kept {s : Slice Neighbour} {entry : Neighbour}
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref cur.neighbours = ok s)
      (read : Slice.index_usize s at_ = ok entry)
      (other : Link.broadcast_hop4 mem cur entry.failed.address = ok false) :
      FailureForgotten mem cur at_ cur
  | cleared {s sMut : Slice Neighbour} {back : Slice Neighbour → N} {entry row : Neighbour}
      {put : Neighbour → Slice Neighbour}
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref cur.neighbours = ok s)
      (read : Slice.index_usize s at_ = ok entry)
      (named : Link.broadcast_hop4 mem cur entry.failed.address = ok true)
      (asMut : mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut cur.neighbours = ok (sMut, back))
      (write : Slice.index_mut_usize sMut at_ = ok (row, put)) :
      FailureForgotten mem cur at_
        { cur with neighbours := back (put { row with failed := NO_NEIGHBOUR.failed }) }

theorem FailureForgotten.frame {M A N O N6 R6 D6 Ow OU : Type _}
    {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {cur start : Link M A N O N6 R6 D6 Ow OU} {at_ : Usize}
    (forgot : FailureForgotten mem cur at_ start) : start = { cur with neighbours := start.neighbours } := by
  cases forgot <;> rfl

/-- Pure inductive effect relation of the neighbour-clearing loop in
    `Link.set_ipv4_broadcasts`. -/
inductive SetIpv4BroadcastsLoopRun
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) :
    Link M A N O N6 R6 D6 Ow OU → Usize → Link M A N O N6 R6 D6 Ow OU → Prop
  | done {cur : Link M A N O N6 R6 D6 Ow OU} {at_ : Usize} :
      ¬ (at_ < cur.neighbours_used) →
      SetIpv4BroadcastsLoopRun mem cur at_ cur
  | clear {cur start mid final : Link M A N O N6 R6 D6 Ow OU} {at_ atNext : Usize}
      {s sMut : Slice Neighbour} {back : Slice Neighbour → N} {entry row : Neighbour}
      {put : Neighbour → Slice Neighbour} :
      at_ < cur.neighbours_used →
      FailureForgotten mem cur at_ start →
      mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref start.neighbours = ok s →
      Slice.index_usize s at_ = ok entry →
      Link.broadcast_hop4 mem start entry.address = ok true →
      Link.forget_neighbour_hint mem start at_ = ok mid →
      mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut mid.neighbours = ok (sMut, back) →
      Slice.index_mut_usize sMut at_ = ok (row, put) →
      at_ + 1#usize = ok atNext →
      SetIpv4BroadcastsLoopRun mem { mid with neighbours := back (put (clearedRow row mid.now)) } atNext final →
      SetIpv4BroadcastsLoopRun mem cur at_ final
  | keep {cur start final : Link M A N O N6 R6 D6 Ow OU} {at_ atNext : Usize}
      {s : Slice Neighbour} {entry : Neighbour} :
      at_ < cur.neighbours_used →
      FailureForgotten mem cur at_ start →
      mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref start.neighbours = ok s →
      Slice.index_usize s at_ = ok entry →
      Link.broadcast_hop4 mem start entry.address = ok false →
      at_ + 1#usize = ok atNext →
      SetIpv4BroadcastsLoopRun mem start atNext final →
      SetIpv4BroadcastsLoopRun mem cur at_ final

theorem SetIpv4BroadcastsLoopRun.broadcasts_eq
    {M A N O N6 R6 D6 Ow OU : Type _}
    {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
    {cur final : Link M A N O N6 R6 D6 Ow OU} {at_ : Usize}
    (r : SetIpv4BroadcastsLoopRun mem cur at_ final) :
    final.ipv4_broadcasts = cur.ipv4_broadcasts ∧
    final.broadcasts_capacity = cur.broadcasts_capacity ∧
    final.broadcasts_len = cur.broadcasts_len := by
  induction r with
  | done _ => exact ⟨rfl, rfl, rfl⟩
  | clear _ hforgot _ _ _ hforget _ _ _ _ ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at hforget
    subst hforget
    rw [hforgot.frame] at ih
    exact ih
  | keep _ hforgot _ _ _ _ _ ih =>
    rw [hforgot.frame] at ih
    exact ih

/-- Witness data produced by `Link::set_ipv4_broadcasts`. -/
structure SetIpv4BroadcastsWitness
    {M A N O N6 R6 D6 Ow OU : Type _} where
  places : Slice U32
  placesBack : Slice U32 → A
  places1 : Slice U32
  broadcastsLen : Usize
  afterLoop : Link M A N O N6 R6 D6 Ow OU
  afterTrim : Link M A N O N6 R6 D6 Ow OU
  arpDue : U64

/-- Pure effect relation of `Link::set_ipv4_broadcasts`. -/
structure SetIpv4BroadcastsRun
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (link : Link M A N O N6 R6 D6 Ow OU) (broadcasts : Slice U32)
    (out : Link M A N O N6 R6 D6 Ow OU)
    (w : @SetIpv4BroadcastsWitness M A N O N6 R6 D6 Ow OU) : Prop where
  bcastMut : mem.coreconvertAsMutSelf_AddressesSliceU32Inst.as_mut link.ipv4_broadcasts =
    ok (w.places, w.placesBack)
  copyRun : Link.set_ipv4_broadcasts_loop0 link.broadcasts_capacity broadcasts w.places 0#usize =
    ok (w.places1, w.broadcastsLen)
  loopRun : SetIpv4BroadcastsLoopRun mem
    { link with ipv4_broadcasts := w.placesBack w.places1, broadcasts_len := w.broadcastsLen }
    0#usize w.afterLoop
  trimCall : Link.trim_neighbours mem w.afterLoop = ok w.afterTrim
  nextArpCall : Link.next_arp mem w.afterTrim = ok w.arpDue
  outEq : out = { w.afterTrim with arp_due := w.arpDue }

private theorem loop1_of_run
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {cur final : Link M A N O N6 R6 D6 Ow OU} {at_ : Usize}
    (r : SetIpv4BroadcastsLoopRun mem cur at_ final) :
    Link.set_ipv4_broadcasts_loop1 mem cur.medium cur.receive_limit cur.device_mtu cur.address
      cur.addresses cur.addresses_len cur.ipv4_broadcasts cur.broadcasts_capacity cur.broadcasts_len
      cur.neighbours cur.neighbours_used cur.neighbour_hint cur.keep_ms cur.unreachable_ms cur.resolution_serial
      cur.nd cur.owed cur.owed_start cur.owed_len cur.owed_up cur.owed_up_start cur.owed_up_len
      cur.upward_notices cur.now cur.due cur.arp_due cur.deferred cur.last_deferral cur.prior_deferral at_ =
      ok (packLink final) := by
  induction r with
  | done hge =>
    conv_lhs => rw [Link.set_ipv4_broadcasts_loop1]
    simp only [hge, ↓reduceIte, packLink]
  | @clear cur start mid final at_ atNext s sMut back entry row put hlt hforgot href hidx hbcast hforget hmut hput hadd _ ih =>
    conv_lhs => rw [Link.set_ipv4_broadcasts_loop1]
    cases cur
    have cleared : (if spacedNow row.asked mid.now = true then do
          let n ← emptied row
          ok (n, fun rows : Slice Neighbour => rows)
        else ok ({ row with kept := .Resolved, «until» := mid.now, want := .No }, fun rows => rows)) =
        ok (clearedRow row mid.now, fun rows => rows) := by
      unfold clearedRow
      split
      · rw [emptied_eq, Std.bind_ok]
      · rfl
    cases hforgot with
    | kept asRef read other =>
      rw [href] at asRef; cases Library.ok_inj asRef
      rw [hidx] at read; cases Library.ok_inj read
      simp only [hlt, ↓reduceIte, href, hidx, other, Bool.false_eq_true, hbcast, hforget, hmut, hput, spaced_eq,
        hadd, Std.bind_ok, Std.uncurry_apply_pair, cleared]
      exact ih
    | cleared asRef read named asMut write =>
      simp only [hlt, ↓reduceIte, asRef, read, named, asMut, write, href, hidx, hbcast, hforget, hmut, hput,
        spaced_eq, hadd, Std.bind_ok, Std.uncurry_apply_pair, cleared]
      exact ih
  | keep hlt hforgot href hidx hbcast hadd _ ih =>
    conv_lhs => rw [Link.set_ipv4_broadcasts_loop1]
    cases cur
    cases hforgot with
    | kept asRef read other =>
      rw [href] at asRef; cases Library.ok_inj asRef
      rw [hidx] at read; cases Library.ok_inj read
      simp only [hlt, ↓reduceIte, href, hidx, other, hbcast, Bool.false_eq_true, hadd, Std.bind_ok]
      exact ih
    | cleared asRef read named asMut write =>
      simp only [hlt, ↓reduceIte, asRef, read, named, asMut, write, href, hidx, hbcast, Bool.false_eq_true, hadd,
        Std.bind_ok, Std.uncurry_apply_pair]
      exact ih

private theorem loop1_to_run_aux
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) :
    ∀ (fuel : Nat) (cur final : Link M A N O N6 R6 D6 Ow OU) (at_ : Usize),
      Usize.max - at_.val ≤ fuel →
      Link.set_ipv4_broadcasts_loop1 mem cur.medium cur.receive_limit cur.device_mtu cur.address
        cur.addresses cur.addresses_len cur.ipv4_broadcasts cur.broadcasts_capacity cur.broadcasts_len
        cur.neighbours cur.neighbours_used cur.neighbour_hint cur.keep_ms cur.unreachable_ms cur.resolution_serial
        cur.nd cur.owed cur.owed_start cur.owed_len cur.owed_up cur.owed_up_start cur.owed_up_len
        cur.upward_notices cur.now cur.due cur.arp_due cur.deferred cur.last_deferral cur.prior_deferral at_ =
        ok (packLink final) →
      SetIpv4BroadcastsLoopRun mem cur at_ final := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur final at_ hfuel h
    conv_lhs at h => rw [Link.set_ipv4_broadcasts_loop1]
    have hnot : ¬ (at_ < cur.neighbours_used) := by
      intro hlt
      have h1 : at_.val < cur.neighbours_used.val := hlt
      have h2 : cur.neighbours_used.val ≤ Usize.max := by scalar_tac
      omega
    simp only [hnot, ↓reduceIte, ok.injEq] at h
    have hEq : cur = final := by
      cases cur; cases final
      simp only [packLink, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl
    subst hEq
    exact .done hnot
  | succ k ih =>
    intro cur final at_ hfuel h
    conv_lhs at h => rw [Link.set_ipv4_broadcasts_loop1]
    by_cases hlt : at_ < cur.neighbours_used
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨s, href, h⟩ := Library.bind_ok_inv h
      obtain ⟨entry, hidx, h⟩ := Library.bind_ok_inv h
      obtain ⟨f, hfailed, h⟩ := Library.bind_ok_inv h
      have hfailed' : Link.broadcast_hop4 mem cur entry.failed.address = ok f := by
        cases cur; exact hfailed
      have hfit : at_.val + 1 ≤ Usize.max := by
        have h1 : at_.val < cur.neighbours_used.val := hlt
        have h2 : cur.neighbours_used.val ≤ Usize.max := by scalar_tac
        omega
      -- The rest of the visit, over the link `start` whose row no longer names such a failure.
      have visit {start : Link M A N O N6 R6 D6 Ow OU} (hforgot : FailureForgotten mem cur at_ start)
          {s1 : Slice Neighbour} {row0 : Neighbour}
          (href1 : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref start.neighbours = ok s1)
          (hidx1 : Slice.index_usize s1 at_ = ok row0)
          (h : (do
            let b ← Link.broadcast_hop4 mem start row0.address
            if b then do
              let mid ← Link.forget_neighbour_hint mem start at_
              let (sMut, back) ← mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut mid.neighbours
              let (row, put) ← Slice.index_mut_usize sMut at_
              let late ← spaced row.asked mid.now
              let (wrote, same) ← if late then do
                  let n ← emptied row
                  ok (n, fun rows : Slice Neighbour => rows)
                else ok ({ row with kept := .Resolved, «until» := mid.now, want := .No }, fun rows => rows)
              let atNext ← at_ + 1#usize
              Link.set_ipv4_broadcasts_loop1 mem mid.medium mid.receive_limit mid.device_mtu mid.address
                mid.addresses mid.addresses_len mid.ipv4_broadcasts mid.broadcasts_capacity mid.broadcasts_len
                (back (same (put wrote))) mid.neighbours_used mid.neighbour_hint mid.keep_ms mid.unreachable_ms
                mid.resolution_serial mid.nd mid.owed mid.owed_start mid.owed_len mid.owed_up mid.owed_up_start
                mid.owed_up_len mid.upward_notices mid.now mid.due mid.arp_due mid.deferred mid.last_deferral
                mid.prior_deferral atNext
            else do
              let atNext ← at_ + 1#usize
              Link.set_ipv4_broadcasts_loop1 mem start.medium start.receive_limit start.device_mtu start.address
                start.addresses start.addresses_len start.ipv4_broadcasts start.broadcasts_capacity
                start.broadcasts_len start.neighbours start.neighbours_used start.neighbour_hint start.keep_ms
                start.unreachable_ms start.resolution_serial start.nd start.owed start.owed_start start.owed_len
                start.owed_up start.owed_up_start start.owed_up_len start.upward_notices start.now start.due
                start.arp_due start.deferred start.last_deferral start.prior_deferral atNext) =
            ok (packLink final)) : SetIpv4BroadcastsLoopRun mem cur at_ final := by
        obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        have h1 : (1#usize : Usize).val = 1 := rfl
        obtain ⟨b, hbcast, h⟩ := Library.bind_ok_inv h
        cases b with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨mid, hforget, h⟩ := Library.bind_ok_inv h
          obtain ⟨⟨sMut, back⟩, hmut, h⟩ := Library.bind_ok_inv h
          simp only [Std.uncurry_apply_pair] at h
          obtain ⟨⟨row, put⟩, hput, h⟩ := Library.bind_ok_inv h
          simp only [Std.uncurry_apply_pair, spaced_eq, Std.bind_ok] at h
          obtain ⟨⟨wrote, same⟩, hwrote, h⟩ := Library.bind_ok_inv h
          simp only [Std.uncurry_apply_pair, hv, Std.bind_ok] at h
          have written : wrote = clearedRow row mid.now ∧ same = fun rows => rows := by
            unfold clearedRow
            split at hwrote <;> rename_i late <;>
              (simp only [late, ↓reduceIte, emptied_eq, Std.bind_ok] at hwrote ⊢
               cases Library.ok_inj hwrote; exact ⟨rfl, rfl⟩)
          obtain ⟨rfl, rfl⟩ := written
          exact .clear hlt hforgot href1 hidx1 hbcast hforget hmut hput hv
            (ih { mid with neighbours := back (put (clearedRow row mid.now)) } final v (by omega) h)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hv, Std.bind_ok] at h
          exact .keep hlt hforgot href1 hidx1 hbcast hv (ih start final v (by omega) h)
      cases f with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨sMut, back⟩, hmut, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        obtain ⟨⟨row, put⟩, hput, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        obtain ⟨s1, href1, h⟩ := Library.bind_ok_inv h
        obtain ⟨row0, hidx1, h⟩ := Library.bind_ok_inv h
        exact visit (.cleared href hidx hfailed' hmut hput) href1 hidx1 (by cases cur; exact h)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hidx, Std.bind_ok] at h
        exact visit (.kept href hidx hfailed') href hidx (by cases cur; exact h)
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      have hEq : cur = final := by
        cases cur; cases final
        simp only [packLink, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl
      subst hEq
      exact .done hlt

/-- The broadcast-table visit leaves the neighbour prefix length unchanged. -/
theorem set_ipv4_broadcasts_loop1_neighbours_used_eq
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (cur final : Link M A N O N6 R6 D6 Ow OU) (at_ : Usize)
    (run : Link.set_ipv4_broadcasts_loop1 mem cur.medium cur.receive_limit cur.device_mtu cur.address
        cur.addresses cur.addresses_len cur.ipv4_broadcasts cur.broadcasts_capacity cur.broadcasts_len
        cur.neighbours cur.neighbours_used cur.neighbour_hint cur.keep_ms cur.unreachable_ms cur.resolution_serial
        cur.nd cur.owed cur.owed_start cur.owed_len cur.owed_up cur.owed_up_start cur.owed_up_len
        cur.upward_notices cur.now cur.due cur.arp_due cur.deferred cur.last_deferral cur.prior_deferral at_ =
      ok (final.medium, final.receive_limit, final.device_mtu, final.address, final.addresses,
        final.addresses_len, final.ipv4_broadcasts, final.broadcasts_capacity, final.broadcasts_len,
        final.neighbours, final.neighbours_used, final.neighbour_hint, final.keep_ms,
        final.unreachable_ms, final.resolution_serial, final.nd, final.owed, final.owed_start, final.owed_len,
        final.owed_up, final.owed_up_start, final.owed_up_len, final.upward_notices,
        final.now, final.due, final.arp_due, final.deferred, final.last_deferral, final.prior_deferral)) :
    final.neighbours_used = cur.neighbours_used := by
  change _ = ok (packLink final) at run
  have trace := loop1_to_run_aux mem (Usize.max - at_.val) cur final at_ (by omega) run
  clear run
  induction trace with
  | done _ => rfl
  | clear _ hforgot _ _ _ hforget _ _ _ _ ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at hforget
    subst hforget
    rw [hforgot.frame] at ih
    exact ih
  | keep _ hforgot _ _ _ _ _ ih =>
    rw [hforgot.frame] at ih
    exact ih

theorem set_ipv4_broadcasts_to_run
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (broadcasts : Slice U32)
    (out : Link M A N O N6 R6 D6 Ow OU)
    (h : Link.set_ipv4_broadcasts mem self broadcasts = ok out) :
    ∃ w, SetIpv4BroadcastsRun mem self broadcasts out w := by
  unfold Link.set_ipv4_broadcasts at h
  obtain ⟨⟨places, back⟩, hmut, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨places1, len⟩, hcopy, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨m, rl, dm, a, addrs, alen, bc, bcap, blen, nb, nbu, nbh, km, um, resolutionSerial, nd_, ow, ows, owl,
    owu, owus, owul, upn, now_, due_, arpd, dfr, ldf, pdf⟩, hloop, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  let afterLoop : Link M A N O N6 R6 D6 Ow OU :=
    { medium := m, receive_limit := rl, device_mtu := dm, address := a, addresses := addrs,
      addresses_len := alen, ipv4_broadcasts := bc, broadcasts_capacity := bcap,
      broadcasts_len := blen, neighbours := nb, neighbours_used := nbu, neighbour_hint := nbh,
      keep_ms := km, unreachable_ms := um, resolution_serial := resolutionSerial, nd := nd_, owed := ow, owed_start := ows,
      owed_len := owl, owed_up := owu, owed_up_start := owus, owed_up_len := owul,
      upward_notices := upn, now := now_, due := due_, arp_due := arpd, deferred := dfr,
      last_deferral := ldf, prior_deferral := pdf }
  obtain ⟨afterTrim, htrim, h⟩ := Library.bind_ok_inv h
  obtain ⟨arpDue, harp, h⟩ := Library.bind_ok_inv h
  obtain rfl := Result.ok_injective h
  exact ⟨{ places := places, placesBack := back, places1 := places1, broadcastsLen := len,
           afterLoop := afterLoop, afterTrim := afterTrim, arpDue := arpDue }, {
    bcastMut := hmut
    copyRun := hcopy
    loopRun := loop1_to_run_aux mem Usize.max
      { self with ipv4_broadcasts := back places1, broadcasts_len := len } afterLoop 0#usize
      (by omega) hloop
    trimCall := htrim
    nextArpCall := harp
    outEq := rfl
  }⟩

theorem set_ipv4_broadcasts_of_run
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (broadcasts : Slice U32)
    (out : Link M A N O N6 R6 D6 Ow OU) {w : @SetIpv4BroadcastsWitness M A N O N6 R6 D6 Ow OU}
    (r : SetIpv4BroadcastsRun mem self broadcasts out w) :
    Link.set_ipv4_broadcasts mem self broadcasts = ok out := by
  unfold Link.set_ipv4_broadcasts
  rw [r.bcastMut, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [r.copyRun, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [loop1_of_run mem r.loopRun, Std.bind_ok]
  simp only [packLink, Std.uncurry_apply_pair, r.trimCall, Std.bind_ok, r.nextArpCall, r.outEq]

/-- Characterization of `Link::set_ipv4_broadcasts` in terms of `SetIpv4BroadcastsRun`. -/
theorem set_ipv4_broadcasts_effect
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (broadcasts : Slice U32)
    (out : Link M A N O N6 R6 D6 Ow OU) :
    Link.set_ipv4_broadcasts mem self broadcasts = ok out ↔
      ∃ w, SetIpv4BroadcastsRun mem self broadcasts out w :=
  ⟨set_ipv4_broadcasts_to_run mem self broadcasts out,
   fun ⟨_, r⟩ => set_ipv4_broadcasts_of_run mem self broadcasts out r⟩

/-- After `Link.set_ipv4_broadcasts`, the active prefix read back from the
broadcast arena equals the first `min broadcasts.length (min capacity arenaLen)`
entries of `broadcasts`, while any stale value remaining in the physical tail
past `out.broadcasts_len` is ignored by `Link.broadcast4` (and `u32::MAX`
remains recognized). -/
theorem set_ipv4_broadcasts_prefix_and_tail
    {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self out : Link M A N O N6 R6 D6 Ow OU) (broadcasts : Slice U32)
    (hrun : Link.set_ipv4_broadcasts mem self broadcasts = ok out)
    (readback : ∀ (a : A) (s s' : Slice U32) (back : Slice U32 → A),
      mem.coreconvertAsMutSelf_AddressesSliceU32Inst.as_mut a = ok (s, back) →
      s'.val.length = s.val.length →
      mem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref (back s') = ok s') :
    ∃ places places1 : Slice U32,
      mem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref out.ipv4_broadcasts = ok places1 ∧
      places1.val.length = places.val.length ∧
      out.broadcasts_len.val =
        min broadcasts.val.length (min self.broadcasts_capacity.val places.val.length) ∧
      places1.val.take out.broadcasts_len.val = broadcasts.val.take out.broadcasts_len.val ∧
      (∀ j, out.broadcasts_len.val ≤ j → places1.val[j]? = places.val[j]?) ∧
      (∀ stale : U32, stale ≠ core.num.U32.MAX →
        stale ∉ broadcasts.val.take out.broadcasts_len.val →
        Link.broadcast4 mem out stale = ok false) ∧
      Link.broadcast4 mem out core.num.U32.MAX = ok true := by
  obtain ⟨w, hw⟩ := set_ipv4_broadcasts_to_run mem self broadcasts out hrun
  obtain ⟨p1, len1, hcopy, hlen1, hfin1, _, hmid1, hpost1⟩ :=
    set_ipv4_broadcasts_loop0_spec self.broadcasts_capacity broadcasts w.places 0#usize
  have hpair : (p1, len1) = (w.places1, w.broadcastsLen) := by
    have := hw.copyRun
    rw [hcopy, ok.injEq] at this
    exact this
  have hp1 : w.places1 = p1 := (Prod.mk.inj hpair).1.symm
  have hlenEq : w.broadcastsLen = len1 := (Prod.mk.inj hpair).2.symm
  have hloopBc := hw.loopRun.broadcasts_eq
  have htrimBc : w.afterTrim.ipv4_broadcasts = w.afterLoop.ipv4_broadcasts ∧
      w.afterTrim.broadcasts_len = w.afterLoop.broadcasts_len := by
    have htr := (trim_neighbours_effect mem w.afterLoop w.afterTrim).mp hw.trimCall
    generalize w.afterTrim = afterTrim at htr
    cases htr
    exact ⟨rfl, rfl⟩
  have houtBcast : out.ipv4_broadcasts = w.placesBack p1 := by
    rw [hw.outEq, htrimBc.1, hloopBc.1, hp1]
  have houtLen : out.broadcasts_len = len1 := by
    rw [hw.outEq, htrimBc.2, hloopBc.2.2, hlenEq]
  have href : mem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref out.ipv4_broadcasts = ok p1 := by
    rw [houtBcast]
    exact readback self.ipv4_broadcasts w.places p1 w.placesBack hw.bcastMut hlen1
  have hfin : len1.val = min broadcasts.val.length (min self.broadcasts_capacity.val w.places.val.length) := by
    simpa using hfin1
  have htake : p1.val.take len1.val = broadcasts.val.take len1.val := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < len1.val
    · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj]
      exact hmid1 j (Nat.zero_le _) hj
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  refine ⟨w.places, p1, href, hlen1, by rw [houtLen, hfin], by rw [houtLen, htake],
    by rw [houtLen]; exact hpost1, ?_, ?_⟩
  · intro stale hnotMax hnotLive
    rw [houtLen] at hnotLive
    exact LinkStationSend.broadcast4_ignores_physical_tail mem out p1 href stale hnotMax
      (by rw [houtLen, htake]; exact hnotLive)
  · obtain ⟨r, er, hr⟩ :=
      LinkStationSend.ok_of_spec (LinkStationSend.broadcast4_spec mem out p1 href core.num.U32.MAX)
    have ht : r = true := hr.mpr (Or.inl rfl)
    rw [er, ht]

end LinkEffect
