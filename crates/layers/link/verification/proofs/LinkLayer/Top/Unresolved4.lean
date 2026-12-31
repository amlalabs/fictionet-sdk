import LinkLayer.Effect.Entry
import LinkLayer.Lemmas.Arp.Clock
import LinkLayer.Lemmas.Arp.Table
import LinkLayer.Lemmas.Receive.Octets
import LinkLayer.Lemmas.StationSend
import LinkLayer.Top.OpenLookup

/-! # Only an ARP packet gives Link the link address of an IPv4 address

`Unresolved4 link address`: Link has no link address for `address`. Every step of a call keeps it, but an ARP packet
(`unresolved4Keeper`). It holds where Link answers `Later` for a frame to `address` (`Unresolved4.of_later`), and where it
holds Link answers `Now` for no such frame (`Unresolved4.not_now`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerResCap LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State} {address : U32} {request : fictionet_interface_packets.Frame U32}

/-- On Ethernet, the table is in order and has no link address for `address`. -/
structure Unresolved4 (link : lm.State) (address : U32) : Prop where
  ethernet : link.medium = .Ethernet
  table : LinkCoherent link ∧ Distinct link
  unknown : Link.destination lm.mem link (.V4 (core.num.U32.to_be_bytes address)) = ok none

/-- Each row that has a link address had it, the clock did not go back, and the medium and the directed broadcasts are the
same. -/
private theorem Unresolved4.of_rows (lacks : Unresolved4 a address) (table : LinkCoherent b ∧ Distinct b)
    (clock : a.now.val ≤ b.now.val) (held : (b.medium, broadcastParts b) = (a.medium, broadcastParts a))
    (rows : ∀ row ∈ b.neighbours.val, row.kept = .Resolved → row ∈ a.neighbours.val) : Unresolved4 b address := by
  obtain ⟨list, count⟩ := Prod.mk.inj (Prod.mk.inj held).2
  have ethernet := (congrArg (·.1) held).trans lacks.ethernet
  have coherent := lacks.table.1
  obtain ⟨limited, multicast, group, rested⟩ := destination_v4_none_group_spec a _ lacks.table.2
    ⟨by simpa using coherent.used_le, fun j past inside n at_ => coherent.tail_empty j past (by simpa using inside) n
      (by simpa [nb_slice_val] using at_)⟩ (by simpa [nb_slice_val] using coherent.hint_valid) lacks.unknown
  obtain ⟨found, run, is⟩ := Library.ok_of_spec (LinkStationSend.destination_v4_spec lm.mem b b.neighbours.to_slice
    (mem_nb_ref _) b.ipv4_broadcasts.to_slice rfl table.1.used_le table.1.hint_ok (core.num.U32.to_be_bytes address))
  cases found with
  | none => exact ⟨ethernet, table, run⟩
  | some mac =>
    exfalso
    rcases is mac rfl with ⟨broadcast, -⟩ | ⟨multi, -⟩ | ⟨row, member, named, known, live, -⟩
    · rcases broadcast with all | ⟨other, octets, all⟩
      · exact limited all
      · obtain rfl := Std.Array.ext _ _ (LinkLayerReceive.map_ofWire_inj octets)
        obtain ⟨_, grouped, is⟩ := Library.ok_of_spec (LinkStationSend.arp_group4_spec lm.mem a a.ipv4_broadcasts.to_slice rfl
          (core.num.U32.from_be_bytes (core.num.U32.to_be_bytes address)))
        obtain rfl := Library.ok_inj (group.symm.trans grouped)
        rcases all with max | listed | linkLocal
        · exact absurd (is.mpr (.inr (.inl max))) Bool.false_ne_true
        · exact absurd (is.mpr (.inr (.inr (by rw [← list, ← count]; exact listed)))) Bool.false_ne_true
        · have := (destination_effect lm.mem a _ _).mpr ⟨_, destination_slot_link_local lm.mem a _ linkLocal⟩
          exact nomatch Library.ok_inj (this.symm.trans lacks.unknown)
    · exact multicast (by simpa [_root_.Link.byteAt, List.getD_eq_getElem?_getD, Option.getD_map] using multi)
    · rw [nb_slice_val] at member
      exact rested row (rows row member known) named ⟨known, clock.trans_lt live⟩

private theorem rows_set {rows : List Neighbour} {i : Nat} {row : Neighbour}
    (write : rows = a.neighbours.val.set i row) (unknown : row.kept ≠ .Resolved) :
    ∀ row ∈ rows, row.kept = .Resolved → row ∈ a.neighbours.val := by
  rw [write]
  exact fun _ member known => (List.mem_or_eq_of_mem_set member).resolve_right fun is => unknown (is ▸ known)

private theorem fail_due_arp_rows {now : U64} (run : Link.fail_due_arp lm.mem a now = ok b) :
    ∀ row ∈ b.neighbours.val, row.kept = .Resolved → row ∈ a.neighbours.val :=
  fail_due_arp_preserves (P := fun s => ∀ row ∈ s.neighbours.val, row.kept = .Resolved → row ∈ a.neighbours.val)
    (fun old queue => (queue_up_keeps_parts lm.mem queue).neighbours ▸ old)
    (fun {s at_ n put _ _} old _ _ write row member known => old row
      (rows_set (a := s) ((nb_index_mut_bounds s.neighbours at_ n put write).2.2 _) (by simp [LinkEffect.failedRow])
        row member known) known)
    (fun _ member _ => member) run

/-- **Every step of a call** keeps it, but an ARP packet. -/
theorem unresolved4Keeper : Keeper (lm := lm) (Unresolved4 · address) fun _ => False := by
  have clock (start : U64) : Keeper (lm := lm) fun s => start.val ≤ s.now.val :=
    clockKeeper (R := fun now => start.val ≤ now.val) fun _ le => le.trans (le_advancedNow _ _)
  have held {parts} : Keeper (lm := lm) fun s => (s.medium, broadcastParts s) = parts :=
    heldKeeper fun same old => (congrArg (fun held => (held.1.2.2.2.2, held.2)) same).trans old
  exact {
    advance := fun {a now} _ h => h.of_rows (neighbourReadyKeeper.advance trivial h.table) (le_advancedNow a.now now) rfl
      fun _ member _ => member
    unch := fun h same step => h.of_rows (neighbourReadyKeeper.unch h.table same step) step.clock.ge
      (held.unch rfl same step) fun _ member _ => same.1 ▸ member
    dfs := fun {a _ _ _} h ran => h.of_rows (neighbourReadyKeeper.dfs h.table ran) ((clock a.now).dfs (Nat.le_refl _) ran)
      (held.dfs rfl ran) (by
        cases (destination_for_send_effect lm.mem _ _ _).mp ran with
        | kept => exact fun _ member _ => member
        | remembered _ _ remember =>
          cases (remember_neighbour_effect lm.mem _ _ _).mp remember
          exact fun _ member _ => member)
    resolve4 := fun {a _ _ _} h at_ ran => h.of_rows (neighbourReadyKeeper.resolve4 h.table at_ ran)
      ((clock a.now).resolve4 (Nat.le_refl _) at_ ran) (held.resolve4 rfl at_ ran) (by
        rcases resolve4_rows h.table at_ ran with rfl | ⟨s, due, -, -, rows⟩
        · exact fun _ member _ => member
        have ended : ∀ row ∈ s.neighbours.val, row.kept = .Resolved → row ∈ a.neighbours.val := by
          cases due with
          | skip => exact fun _ member _ => member
          | fail _ ran => exact fail_due_arp_rows ran
        rcases rows with same | ⟨_, _, _, -, wrote, open_, -⟩
        · exact fun row member => ended row (same ▸ member)
        · exact fun row member known =>
            ended row (rows_set wrote (fun known => by simp [known] at open_) row member known) known)
    requestHeader := fun {a b o} h ran => h.of_rows (neighbourReadyKeeper.requestHeader h.table ran)
      ((clock a.now).requestHeader (Nat.le_refl _) ran) (held.requestHeader rfl ran) (by
        cases (request_header_effect lm.mem a o b).mp ran with
        | early => exact fun _ member _ => member
        | scanned _ failed scan => exact fun row member => fail_due_arp_rows failed row (by rwa [scan.frame] at member))
    writeRequest := fun {a _ _ _} h ran => h.of_rows (neighbourReadyKeeper.writeRequest h.table ran)
      ((clock a.now).writeRequest (Nat.le_refl _) ran) (held.writeRequest rfl ran) (by
        obtain ⟨at_, count, -, -, none, some⟩ := write_request_effect lm.mem ran
        by_cases same : at_ = count
        · rw [none same]; exact fun _ member _ => member
        · obtain ⟨⟨_, _, asMut, _, _, _, index, write⟩, -⟩ := some same
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ((mem_nb_mut _).symm.trans asMut))
          obtain ⟨_, _, wrote⟩ := nb_index_mut_bounds _ _ _ _ index
          exact rows_set ((congrArg (·.val) write.1).trans (wrote _)) (by simp))
    failDueArp := fun {a _ _} h at_ ran => h.of_rows (neighbourReadyKeeper.failDueArp h.table at_ ran)
      ((clock a.now).failDueArp (Nat.le_refl _) at_ ran) (held.failDueArp rfl at_ ran) (fail_due_arp_rows ran)
    arp := fun heard _ _ => heard.elim
    notice := fun took fewer h => h.of_rows (neighbourReadyKeeper.notice took fewer h.table) le_rfl rfl
      fun _ member _ => member }

/-- The same table, clock, medium and directed broadcasts. -/
theorem Unresolved4.same (lacks : Unresolved4 a address) (table : LinkCoherent b ∧ Distinct b) (clock : b.now = a.now)
    (held : (b.medium, broadcastParts b) = (a.medium, broadcastParts a)) (rows : b.neighbours = a.neighbours) :
        Unresolved4 b address :=
  lacks.of_rows table (clock ▸ le_rfl) held fun _ member _ => rows ▸ member

/-- **Link has no link address for an IPv4 hop that it answers `Later` for.** -/
theorem Unresolved4.of_later (table : LinkCoherent a ∧ Distinct a)
    (to_ : request.next_hop = .V4 (core.num.U32.to_be_bytes address)) (later : lm.layer.header a request = ok (.Later, b)) :
    Unresolved4 a address := by
  cases (header_effect lm.mem a request _).mp (header_answer_of_ok lm.mem a b request _ later) with
  | v4 _ ethernet hop send => cases send with
    | waiting unknown => exact ⟨ethernet, table, fictionet_core.addresses.Address.V4.inj (to_.symm.trans hop) ▸ unknown⟩
  | v6 _ _ _ hop _ => rw [to_] at hop; cases hop

/-- **It answers `Now` for a frame to another hop only.** -/
theorem Unresolved4.not_now (lacks : Unresolved4 a address) {header}
    (now_ : lm.layer.header a request = ok (.Now header, b)) :
    request.next_hop ≠ .V4 (core.num.U32.to_be_bytes address) := by
  intro to_
  cases (header_effect lm.mem a request _).mp (header_answer_of_ok lm.mem a b request _ now_) with
  | bare _ _ bare => cases bare.symm.trans lacks.ethernet
  | v4 _ _ hop send => cases send with
    | resolved known =>
      cases fictionet_core.addresses.Address.V4.inj (to_.symm.trans hop)
      cases Library.ok_inj (known.symm.trans lacks.unknown)
  | v6 _ _ _ hop _ => rw [to_] at hop; cases hop

end LinkLayerTop
