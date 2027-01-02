import LinkLayer.Lemmas.Arp.Table
import LinkLayer.Lemmas.Receive.Octets
import LinkLayer.Lemmas.StationSend
import LinkLayer.Step.Driven.Notices.Arp
import LinkLayer.Step.Driven.Plan.ArpRest

/-! # The ARP table while the sending side goes on at one time

`ArpRests a b`: from `a` to `b` no lookup of an IPv4 address failed, and none was answered. The steps keep it at the clock of
`b`, since a request written now is not late. So what had no link address, and did not fail, still has none and did not
(`ArpRests.unanswered`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerReady LinkLayerResCap LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b c : lm.State}

/-- No lookup is over, or with no address to ask from Link ends none before its timer. -/
def NoneOver (link : lm.State) : Prop :=
  NoSpent link link.now ∨ link.addresses_len = 0#usize ∧ link.now.val < link.arp_due.val

/-- No lookup of `b` is over, and what `b` knows or holds back `a` did too. -/
structure ArpRests (a b : lm.State) : Prop where
  table : LinkCoherent b ∧ Distinct b
  spent : NoneOver b
  known : ∀ row ∈ b.neighbours.val, row.kept = .Resolved → row ∈ a.neighbours.val
  failed : ∀ row ∈ b.neighbours.val, ∃ old ∈ a.neighbours.val, old.failed = row.failed

namespace ArpRests

theorem refl (table : LinkCoherent a ∧ Distinct a) (spent : NoneOver a) : ArpRests a a :=
  ⟨table, spent, fun _ member _ => member, fun row member => ⟨row, member, rfl⟩⟩

/-- A step that leaves the rows. -/
theorem same (rests : ArpRests a b) (table : LinkCoherent c ∧ Distinct c) (rows : c.neighbours = b.neighbours)
    (clock : c.now = b.now) (timer : b.addresses_len = 0#usize → b.now.val < b.arp_due.val → timerParts c = timerParts b) :
    ArpRests a c :=
  ⟨table, rests.spent.imp (fun spent => by unfold NoSpent; rw [rows, clock]; exact spent) (fun ⟨none_, early⟩ => by
    have same := timer none_ early
    simp only [timerParts, addressParts, Prod.mk.injEq] at same
    rw [same.1.2, same.2, clock]
    exact ⟨none_, early⟩), rows ▸ rests.known, rows ▸ rests.failed⟩

/-- One row written, for a lookup. -/
private theorem written {i : Nat} {old new : Neighbour} (rests : ArpRests a b) (table : LinkCoherent c ∧ Distinct c)
    (addressed : b.addresses_len ≠ 0#usize)
    (read : b.neighbours.val[i]? = some old) (write : c.neighbours.val = b.neighbours.val.set i new) (clock : c.now = b.now)
    (spent : ArpFailureDue new b.now → ArpFailureDue old b.now) (unknown : new.kept ≠ .Resolved) (failed : new.failed = old.failed) :
    ArpRests a c := by
  have member := List.mem_of_getElem? read
  have rest := rests.spent.resolve_right (addressed ·.1)
  refine ⟨table, .inl fun row there => ?_, fun row there => ?_, fun row there => ?_⟩ <;> rw [write] at there <;>
    rcases List.mem_or_eq_of_mem_set there with before | rfl
  · exact clock ▸ rest row before
  · exact clock ▸ mt spent (rest old member)
  · exact rests.known row before
  · exact fun known => absurd known unknown
  · exact rests.failed row before
  · exact failed ▸ rests.failed old member

private theorem lookupRow_failed (at_ count : Usize) (pending : Bool) (address : U32) (row : Neighbour) :
    (lookupRow at_ count pending address row).failed = row.failed := by
  unfold lookupRow startRow
  exact (roundRow_failed _ _).trans (by split <;> rfl)

/-- No lookup is over, so none is ended. -/
theorem fail_due_arp {now : U64} (rests : ArpRests a b) (clock : now.val ≤ b.now.val) (due : b.arp_due.val ≤ now.val)
    (run : Link.fail_due_arp lm.mem b now = ok c) :
    c = b := by
  have rest := rests.spent.resolve_right (by omega)
  refine Library.ok_inj (run.symm.trans (fail_rest fun row member due => rest row member ⟨due.1, due.2.1, ?_, ?_⟩))
  · have late := due.2.2.1
    rw [LinkLayerArp.spaced_spec, ok.injEq] at late ⊢
    cases asked : row.asked with
    | Never => rfl
    | At t =>
      simp only [asked, decide_eq_true_eq] at late ⊢
      omega
  · exact due.2.2.2.trans clock

theorem resolve4 {address : U32} (rests : ArpRests a b) (run : Link.resolve4 lm.mem b b.now address = ok c) : ArpRests a c := by
  have table := neighbourReadyKeeper.resolve4 rests.table le_rfl run
  have hdue : ∀ {s1}, Resolve4Due lm.mem b b.now s1 → s1 = b := fun due => by
    cases due with
    | skip => rfl
    | fail hge ran => exact rests.fail_due_arp le_rfl hge ran
  cases (resolve4_effect lm.mem _ _ _ _).mp run with
  | group => exact rests
  | failed _ _ due | unaddressed _ _ _ due | held _ _ _ _ _ _ _ due => rw [hdue due]; exact rests
  | full _ _ addressed _ _ _ _ _ _ ask due =>
    obtain rfl := hdue due
    have asked := ask_at_keeps_parts lm.mem ask
    exact rests.same table asked.neighbours asked.now fun none_ => absurd none_ addressed
  | @taken s1 _ count at_ _ _ _ addressed _ _ _ tail due =>
    obtain rfl := hdue due
    cases tail with
    | noCredit => exact rests
    | @write _ _ before _ _ _ _ _ _ _ asRef read _ _ forget asMut index _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      obtain rfl := Library.ok_inj ((mem_nb_ref _).symm.trans asRef)
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((mem_nb_mut _).symm.trans asMut)
      obtain ⟨_, here⟩ := nb_index_bounds _ _ _ read
      obtain ⟨_, here', write⟩ := nb_index_mut_bounds _ _ _ _ index
      obtain rfl := Option.some.inj (here.symm.trans here')
      have asked := ask_at_keeps_parts lm.mem ask
      refine rests.written table addressed here (by rw [asked.neighbours]; exact write _) asked.now lookupRow_spent (fun known => ?_)
        (lookupRow_failed ..)
      have pending := lookupRow_pending at_ count address before
      rw [known] at pending
      cases pending

theorem write_request {out out' : Slice U8} (rests : ArpRests a b) (run : Link.write_request lm.mem b out = ok (true, c, out')) :
    ArpRests a c := by
  have table := neighbourReadyKeeper.writeRequest rests.table run
  obtain ⟨at_, count, wanted, len, none, some⟩ := write_request_effect lm.mem run
  by_cases same : at_ = count
  · rw [none same]; exact rests
  · have addressed : b.addresses_len ≠ 0#usize := fun none_ => same
      (Library.ok_inj (wanted.symm.trans ((wanted_effect lm.mem _ _ _).mpr (.unaddressed len none_))))
    obtain ⟨⟨_, _, asMut, row, _, sent, index, write⟩, -, kept⟩ := some same
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((mem_nb_mut _).symm.trans asMut)
    obtain ⟨_, read, wrote⟩ := nb_index_mut_bounds _ _ _ _ index
    refine rests.written (new := { row with kept := .Unresolved, sent, asked := .At b.now }) table addressed read
      ((congrArg (·.val) write.1).trans (wrote _)) kept.now (fun due => ?_) (by simp) rfl
    have late := due.2.2.1
    rw [LinkLayerArp.spaced_spec, ok.injEq, decide_eq_true_eq] at late
    exact absurd late (by simp)

/-- **What had no link address and did not fail still has none and did not.** -/
theorem unanswered (rests : ArpRests a b) (table : LinkCoherent a ∧ Distinct a) (clock : b.now = a.now)
    (broadcasts : broadcastParts b = broadcastParts a) {hop : Std.Array U8 4#usize}
    (unknown : Link.destination lm.mem a (.V4 hop) = ok none) (open_ : Link.resolution_failed lm.mem a (.V4 hop) = ok false) :
    Link.destination lm.mem b (.V4 hop) = ok none ∧ Link.resolution_failed lm.mem b (.V4 hop) = ok false := by
  obtain ⟨list, count⟩ := Prod.mk.inj broadcasts
  constructor
  · have coherent := table.1
    obtain ⟨limited, multicast, group, held⟩ := destination_v4_none_group_spec a hop table.2
      ⟨by simpa using coherent.used_le, fun j past inside n at_ => coherent.tail_empty j past (by simpa using inside) n
        (by simpa [Array.val_to_slice] using at_)⟩ (by simpa [Array.val_to_slice] using coherent.hint_valid) unknown
    obtain ⟨found, run, is⟩ := Library.ok_of_spec (LinkStationSend.destination_v4_spec lm.mem b b.neighbours.to_slice
      (mem_nb_ref _) b.ipv4_broadcasts.to_slice rfl rests.table.1.used_le rests.table.1.hint_ok hop)
    cases found with
    | none => exact run
    | some mac =>
      exfalso
      rcases is mac rfl with ⟨broadcast, -⟩ | ⟨multi, -⟩ | ⟨row, member, named, known, live, -⟩
      · rcases broadcast with all | ⟨other, octets, all⟩
        · exact limited all
        · obtain rfl : hop = other := Std.Array.ext _ _ (LinkLayerReceive.map_ofWire_inj octets)
          obtain ⟨_, grouped, is⟩ := Library.ok_of_spec
            (LinkStationSend.arp_group4_spec lm.mem a a.ipv4_broadcasts.to_slice rfl (core.num.U32.from_be_bytes hop))
          obtain rfl := Library.ok_inj (group.symm.trans grouped)
          rcases all with max | listed | linkLocal
          · exact absurd (is.mpr (.inr (.inl max))) Bool.false_ne_true
          · exact absurd (is.mpr (.inr (.inr (by rw [← list, ← count]; exact listed)))) Bool.false_ne_true
          · have := (destination_effect lm.mem a _ _).mpr ⟨_, destination_slot_link_local lm.mem a hop linkLocal⟩
            exact nomatch Library.ok_inj (this.symm.trans unknown)
      · exact multicast (by simpa [_root_.Link.byteAt, List.getD_eq_getElem?_getD, Option.getD_map] using multi)
      · rw [nb_slice_val] at member
        exact held row (rests.known row member known) named ⟨known, clock ▸ live⟩
  · obtain ⟨failed, run, is⟩ := resolution_failed4_read b hop
    obtain ⟨_, run', is'⟩ := resolution_failed4_read a hop
    obtain rfl := Library.ok_inj (open_.symm.trans run')
    rw [run, ok.injEq, Bool.eq_false_iff]
    intro failed
    obtain ⟨row, member, named, live⟩ := is.mp failed
    obtain ⟨old, there, same⟩ := rests.failed row member
    exact absurd (is'.mpr ⟨old, there, same ▸ named, by rw [same, ← clock]; exact live⟩) Bool.false_ne_true

end ArpRests

end LinkLayerTop
