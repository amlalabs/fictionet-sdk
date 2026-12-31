import DnsEngine.Lemmas.Responder.Lookup.Returns.AddOnce
import DnsEngine.Lemmas.Responder.Lookup.Returns.Staging

/-! # `dname` returns -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsResponderLookupNegative (NameIs)
open DnsEffect.Responder.Resolve (Dname.Shape Dname.Tail dname_effect)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
variable {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ length : Usize} {n : Dns.Name}

/-- `dname` finds the octets of the labels that the name has before the DNAME's owner. -/
private theorem shape_returns (hlaw : DnsResponderArena.MemoryLawful MI) (named : NameIs MI s rp at_ length n) {d : Usize}
    {row : responder.RecordRow} (read : responder.store.Server.record MI s d = ok row) {limit : Nat} {owner : Dns.Name}
    (stored : NameAt (octetsOf MI s) limit row.owner.val row.owner_len.val owner) (below : owner.length ≤ n.length) :
    ∃ pre, Dname.Shape MI s d at_ row pre ∧ pre.val ≤ 255 := by
  obtain ⟨st, view⟩ := ref_ok hlaw.stage s.arenas.stage
  have here : NameHere st at_ n := .staged named.1 (named.2.2 st view)
  obtain ⟨_, octets, same⟩ := octets_ok MI hlaw s
  obtain ⟨above, ownerLabels, isAbove⟩ := labels_returns (.stored same stored)
  obtain ⟨labels, nameLabels, isLabels⟩ := labels_returns here
  obtain ⟨up, isUp⟩ := DnsNameWire.usize_at (labels.val - above.val) (by scalar_tac)
  obtain ⟨skipped, skip, -, ends⟩ := skip_returns here (k := up) (by omega)
  have split := congrArg List.length (flat_split n up.val)
  rw [List.length_append] at split
  have short : n.flat.length ≤ 255 := by rw [flat_length]; exact named.1.2
  obtain ⟨pre, isPre⟩ := DnsNameWire.usize_at (skipped.val - at_.val) (by scalar_tac)
  exact ⟨pre, .mk read view octets ownerLabels nameLabels (by omega) skip (by omega), by omega⟩

/-- `dname` stages the new name and adds the CNAME that leads to it, or finds no room. -/
private theorem tail_returns (hlaw : DnsResponderArena.MemoryLawful MI) (inv : Inv MI config held .Answer s rp)
    (named : NameIn MI s rp at_ length) (row : responder.RecordRow) (pre newLength : Usize) :
    ∃ r s' rp', Dname.Tail MI s rp at_ length row pre newLength r s' rp' := by
  obtain ⟨st, _, view, _, _, ends⟩ := named_here hlaw named
  obtain ⟨_, rows⟩ := inv.rows
  obtain ⟨newName, s2, rp2, again⟩ := stage_again_returns hlaw s rp pre (from_ := at_) (by omega) (by
    obtain ⟨_, _, built⟩ := rows.built
    intro _ view
    rw [built.stage_ref, ok.injEq] at view
    exact view ▸ built.staged_le)
  cases newName with
  | none => exact ⟨_, _, _, .againFull again⟩
  | some newName =>
  obtain ⟨_, _, _, copied⟩ := stage_again_prefix MI hlaw s rp at_ pre st view again
  have grown := copied.staged_val
  have fits := copied.dst_le
  have counted := rows_counted inv.good rows.built
  obtain ⟨oc, octets, _⟩ := octets_ok MI hlaw s2
  rw [DnsEffect.Responder.Store.octets_eq] at octets
  obtain ⟨dataAt, _, _, data⟩ := stage_octets_returns hlaw s2 rp2 row.data row.data_len octets
  cases dataAt with
  | none => exact ⟨_, _, _, .dataFull again data⟩
  | some =>
  cases stage_octets_staged MI hlaw s2 rp2 _ _ _ (by rw [copied.server_eq]; exact copied.stage_ref)
    (by rw [copied.reply_eq, copied.len_eq]; exact fits) oc octets data with
  | @copied stage' _ staged' _ _ _ _ grown' =>
  obtain ⟨nameEnd, isNameEnd⟩ := DnsNameWire.usize_at (at_.val + length.val) (by scalar_tac)
  obtain ⟨_, _, _, push⟩ := push_returns hlaw (s := { s2 with arenas := { s2.arenas with stage := stage' } }) (rp := { rp2 with staged := staged' })
    .Answer ⟨⟨⟨at_, nameEnd⟩⟩, _, _, _, ⟨_, _⟩⟩ (by rw [copied.reply_eq]; exact counted)
  exact ⟨_, _, _, .pushed again data isNameEnd (by rw [grown', copied.reply_eq, copied.at_eq, grown]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ push⟩

/-- `dname` returns for a DNAME above a staged name. -/
theorem dname_returns (hlaw : DnsResponderArena.MemoryLawful MI) (inv : Inv MI config held .Answer s rp) (named : NameIs MI s rp at_ length n)
    {z d : Usize} {inRows : d.val < (recordRows MI s).length} {y : Dns.RR} (above : DnameAboveSomeAt MI s z n d inRows y) :
    ∃ r s' rp', responder.resolve.Server.dname MI s rp d at_ length = ok (r, s', rp') := by
  have inUse := above.in_records
  obtain ⟨r, s1, rp1, once⟩ := add_once_returns hlaw inv le_rfl inUse
  cases r with
  | Err => exact ⟨_, _, _, (dname_effect ..).mpr (.onceFull once)⟩
  | Ok =>
  have moves := DnsResponderLookupFrame.add_once_moves MI hlaw rp.staged.val _ s rp d le_rfl (stageLen_of MI hlaw s).choose_spec once
  have named := named.moves moves hlaw
  obtain ⟨_, _, read, stored⟩ := row_view MI hlaw (inv.good.toW MI none) d inUse
  have isRow := stored.rr
  rw [above.rr_eq, Option.some.injEq] at isRow; subst isRow
  obtain ⟨pre, shape, short⟩ := shape_returns hlaw named (by rw [moves.keeps.record]; exact read)
    (by rw [(DnsResponderLookupExact.keeps_rows MI moves.keeps).2.1]; exact stored.owner) (DnsResponderNames.atOrBelow_length above.at_or_below)
  obtain ⟨newLength, isNew⟩ := DnsNameWire.usize_at (pre.val + ((recordRows MI s)[d.val]).data_len.val) (by have := stored.rdlen; scalar_tac)
  by_cases fits : newLength.val ≤ responder.names.NAME_MAX.val
  · obtain ⟨_, _, _, tail⟩ := tail_returns hlaw ((add_once_inv MI hlaw inv d inUse once).2 rfl) ⟨n, named⟩ ((recordRows MI s)[d.val]) pre newLength
    exact ⟨_, _, _, (dname_effect ..).mpr (.short once shape isNew fits tail)⟩
  · exact ⟨_, _, _, (dname_effect ..).mpr (.long once shape isNew (by omega))⟩

end DnsResponderLookupReturns
