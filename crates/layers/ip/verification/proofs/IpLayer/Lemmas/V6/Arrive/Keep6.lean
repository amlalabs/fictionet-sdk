import IpLayer.Top.PlacesTaken
import IpLayer.Lemmas.SpecFields.FragEvent6
import IpLayer.Lemmas.V4.SlotFor4
import IpLayer.Lemmas.V6.Arrive.Settled6
import IpLayer.Top.Fragment.FullTable

/-! # `v6.keep`

`v6_keep_spec`: `v6.keep` takes a fragment that can be read into the table and does what the rules say, whatever the
addresses, groups and routes of the host. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tables host : HostConfig} {q : Whole.State} {t : Nat}
  {cast : fictionet_interface_packets.LinkCast} {p : Slice U8} {h : fictionet_proto_ip.ipv6.Packet} {at_f : Usize}
  {f : fictionet_proto_ip.ipv6.Fragment} {start from_ : Usize} {data : Slice U8} {group : Bool}
  {r r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {i : Usize}

/-- What `v6.keep` reads of the table `r` when no reassembly of the fragment's datagram is past its deadline: the rules
have the entries of `r`, none of them whole, none is due when the table is full, and the datagram has a place. -/
structure Ready6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (tables : HostConfig) (q : Whole.State) (t : Nat)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (k : Key) : Prop where
  table : Table6 mem tables r q.reasm
  free : q.held = none
  unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z
  slots : q.slots = r.count.val
  unexpired : ∀ entry, (k, entry) ∈ q.reasm → t < entry.deadline
  placed : ¬ Whole.Unplaced q k
  none_due : (∀ entry, (k, entry) ∉ q.reasm) → q.slots ≤ q.reasm.length → ∀ e ∈ q.reasm, t < e.2.deadline

/-- No slot: the datagram is abandoned and nothing changes. -/
private theorem Ready6.no_slot (ready : Ready6 mem tables q t r (keyOf (gatherKey h f)))
    (a : Arrived6 host p h at_f f start from_ data)
    (none_ : ∃ entry, (keyOf (gatherKey h f), entry) ∈ q.reasm ∧ entry.abandoned = true) :
    Keeps6 mem tables host q t (wire p.val) group at_f.val h.field.val r none r := by
  have table := ready.table
  have unexpired := ready.unexpired
  rw [a.piece.key_eq] at none_ unexpired
  have step := frag6_no_slot (ch := ipChoices) (group := group) ready.free a.well a.addressed a.walk a.queueable
    table.inv.pairwise unexpired ready.unfinished none_
  exact .waits step
    { table with count := rfl, data_max := rfl, added := fun _ member => .inl member }
    ready.unfinished

/-- A slot: it gathers the datagram's fragments, kept or none yet. -/
private theorem Ready6.slot (native : protocolConfig6 host = protocolConfig6 tables)
    (ready : Ready6 mem tables q t r (keyOf (gatherKey h f)))
    (a : Arrived6 host p h at_f f start from_ data) {eff : U64} (time : eff.val = t)
    (post : SlotFor4Post mem tables r q.reasm (gatherKey h f) eff v6.REASSEMBLY_MS i r0) (inside : i.val < r.count.val) :
    ∃ before slots octets base,
      Joining6 mem tables host q t group p h at_f (gatherKey h f) r r0 i before slots octets (keyOf (gatherKey h f)) base := by
  have key_eq := a.piece.key_eq
  obtain ⟨before, inv, cases_, found⟩ := post.slot inside
  obtain ⟨slots, octets, slices⟩ := inv.wf.memSlices
  obtain ⟨within, base, gathers⟩ := found slots octets slices.slots_ref slices.memory_ref
  have waits : base.abandoned = false := by
    rcases gathers.slot_matches.phaseMatch with ⟨_, no⟩ | ⟨no, _⟩
    · exact no
    · rw [gathers.phase_gathering] at no; cases no
  have lasts : timeout host (.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val)) =
      v6.REASSEMBLY_MS.val := by unfold timeout v6.REASSEMBLY_MS; rfl
  rw [key_eq, time, ← lasts] at cases_
  have member := gathers.mem
  have unexpired := ready.unexpired
  have none_due := ready.none_due
  have placed := ready.placed
  rw [key_eq] at member unexpired none_due placed
  have hcases : Whole.SlotTable4 host q
      (.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val)) t before := by
    rcases cases_ with h1 | ⟨hfresh, hbefore⟩
    · exact .inl h1
    · refine .inr ⟨hfresh, ⟨Whole.room_of_placed placed hfresh, none_due hfresh⟩, ?_⟩
      rw [ready.slots]; exact hbefore
  obtain ⟨-, -, old, -, takes, whole⟩ := Whole.frag6_event (ch := ipChoices) (group := group) rfl ready.free a.well
    a.addressed a.walk a.queueable before base member waits hcases unexpired
  refine ⟨before, slots, octets, base, native, ready.table, ready.free, ready.unfinished, key_eq, rfl, ?_,
    fun r' => by rw [key_eq]; exact Whole.keep_eq_map hcases r', ?_, post.count, post.data_max,
    post.holding, fun _ => gathers.slot_matches, ?_, ?_, fun over => ?_, fun apart => ?_⟩
  · exact ⟨rfl, rfl, inv, slices, by rw [post.count]; exact inside, fun _ => ⟨gathers.phase_gathering, gathers.key_eq⟩, rfl⟩
  · intro e he
    have hne : e.1 ≠ keyOf (gatherKey h f) := of_decide_eq_true (List.mem_filter.mp he).2
    have hmem : e ∈ before := (List.mem_filter.mp he).1
    rcases hcases with ⟨rfl, _⟩ | ⟨_, _, hbefore⟩
    · exact hmem
    · rw [hbefore] at hmem
      rcases List.mem_append.mp hmem with h1 | h1
      · split_ifs at h1
        · cases hq : q.reasm with
          | nil => simp [hq] at h1
          | cons _ _ => exact List.mem_cons_of_mem _ (by simpa [hq] using h1)
        · exact h1
      · rw [List.mem_singleton.mp h1] at hne
        exact absurd key_eq.symm hne
  · rw [key_eq]
    rcases old with old | rfl
    · exact ready.table.stored _ _ old ⟨_, _, _, rfl⟩
    · exact ⟨nofun, nofun, nofun⟩
  · rw [key_eq]
    rcases old with old | rfl
    · exact .inl old
    · exact .inr ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_left over] at takes whole
    rw [key_eq]; exact ⟨takes, whole⟩
  · rw [ite_eq_right apart] at takes whole
    rw [key_eq]; exact ⟨takes, whole⟩

/-- The slot takes the fragment: it overlaps, does not fit, waits for more, or makes the datagram whole. -/
private theorem Joining6.keeps {before : List (Key × Reassembly)} {slots : Slice reasm.Slot} {octets : Slice U8} {k : Key}
    {base : Reassembly} {head : Slice U8}
    (j : Joining6 mem tables host q t (cast != .Unicast) p h at_f (gatherKey h f) r r0 i before slots octets k base)
    (a : Arrived6 host p h at_f f start from_ data) (heads : HeadReads p h at_f from_ data head)
    (room : start.val + data.length ≤ r0.data_max.val) :
    ∃ placed r1 whole r2, reasm.Reassembly.place mem r0 i start data .Refused = ok (placed, r1) ∧
      v6.join mem r1 i placed f h cast head = ok (whole, r2) ∧
      Keeps6 mem tables host q t (wire p.val) (cast != .Unicast) at_f.val h.field.val r (if whole then some i else none) r2 := by
  obtain ⟨within, gathers, -⟩ := j.slot
  have slices := j.gathering.slices
  have held := (j.matches_ within).gathering gathers
  obtain ⟨placed, r1, post⟩ := reasm_place_exc_spec mem r0 i start data .Refused j.gathering.inv.wf j.gathering.inside room
    fun _ read _ => by obtain rfl := Library.ok_inj (slices.slots_ref.symm.trans read); exact gathers
  obtain ⟨slots1, octets1, slices1⟩ := post.wf.memSlices
  obtain ⟨overlaps, same, -⟩ := post.on_data a.some_ slots octets slots1 octets1 slices.slots_ref slices.memory_ref
    slices1.slots_ref slices1.memory_ref
  have over := v6_gather_place_overlap r0.data_max.val start.val data.length j.gathering.inv.wf.dataMaxAligned room a.some_
    base (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val) a.piece.start_eq a.piece.finish
    (a.piece.start_eq ▸ a.piece.aligned) j.stored.2.1 held.fragments_ok _ held.blocks_marked placed overlaps
  refine ⟨placed, r1, ?_⟩
  cases placed with
  | Overlap =>
    obtain rfl := same rfl
    obtain ⟨r2, abandoned, keeps⟩ := j.overlap (over.mp rfl)
    exact ⟨false, r2, post.ok_eq, v6_join_overlap abandoned, keeps⟩
  | In =>
    have apart : ¬ ∃ g ∈ base.fragments, Overlap (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val) g :=
      fun yes => by cases over.mpr yes
    rcases j.fits a heads apart room within post with
      ⟨r2, run, next, unfit⟩ | ⟨r2, slots2, octets2, end_, total, ecn, reach, end_val, fits, filled⟩
    · exact ⟨false, r2, post.ok_eq, run, (j.joins apart).ends j.free j.key_eq unfit (j.rest_keep _) next⟩
    · obtain ⟨whole, r3, run, keeps⟩ := j.filled a heads apart within end_val room fits filled
      exact ⟨whole, r3, post.ok_eq, run, keeps⟩

/-- **`v6.keep`.** After the expiry before the fragment, the table takes the fragment as the rules say. -/
theorem v6_keep_spec {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now eff : U64}
    (native : protocolConfig6 host = protocolConfig6 tables) (a : Arrived6 host p h at_f f start from_ data)
    (room : start.val + data.length ≤ s1.reasm.data_max.val) (kept : s1.reasm.data_max = s.reasm.data_max)
    (clock : (if now > s.host.now then now else s.host.now) = eff)
    (time : eff.val = t) (expired : Ip.expire_key mem s (gatherKey h f) eff = ok s1)
    (placed : Ip.unplaced mem s1 (gatherKey h f) = ok false)
    (ready : Ready6 mem tables q t s1.reasm (keyOf (gatherKey h f))) :
    ∃ answer r', v6.keep mem s now cast p h at_f =
        ok (answer, { s1 with host := { s1.host with now := eff }, reasm := r' }) ∧
      Keeps6 mem tables host q t (wire p.val) (cast != .Unicast) at_f.val h.field.val s1.reasm answer r' := by
  obtain ⟨head, heads⟩ := a.reads.head
  have some_ := a.some_
  obtain ⟨i, r0, post⟩ := v4_slot_for_spec mem tables s1.reasm q.reasm (gatherKey h f) eff v6.REASSEMBLY_MS ready.table.inv
    rfl ready.table.none_held (by omega) (by
      rw [show v6.REASSEMBLY_MS.val = 60000 by unfold v6.REASSEMBLY_MS; rfl]; simp [U64.max, U64.numBits])
  have run := v6_keep_run (cast := cast) a.reads a.some_ a.near (kept ▸ room) clock expired placed post.run heads
  by_cases full : i = r0.count
  · obtain ⟨rfl, none_⟩ := post.no_slot (full.trans post.count)
    exact ⟨none, s1.reasm, run.trans (ite_eq_left full), ready.no_slot a none_⟩
  · have inside : i.val < s1.reasm.count.val := Nat.lt_of_le_of_ne post.idx_le fun same =>
      full ((UScalar.eq_of_val_eq same).trans post.count.symm)
    obtain ⟨before, slots, octets, base, j⟩ := ready.slot (group := cast != .Unicast) native a time post inside
    obtain ⟨placed, r1, whole, r2, place, join, keeps⟩ := j.keeps a heads (by rw [post.data_max]; exact room)
    refine ⟨_, r2, ?_, keeps⟩
    rw [run, ite_eq_right full]
    simp only [place, join, bind_ok, Std.uncurry_apply_pair]
    cases whole <;> rfl

end IpLayerV6
