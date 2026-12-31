import DnsEngine.Lemmas.Responder.Lookup.NoDupBase
import DnsEngine.Lemmas.Responder.Lookup.RRSets

/-! # The additional section while the addresses of a host go in

`addresses_of` compares a row with the answers, and with the additional records from before it began. It need not compare the row with the ones
that it added itself: they are of earlier rows, and no zone holds an RR twice. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderFinish DnsResponderLookupFrame DnsResponderLookupBuilt
open DnsEffect.Responder.Resolve (AddressesOf.At Additionals)
open DnsResponderLookupRRSets (SameOwnerClassType rrset_among_rfc not_answered)

set_option autoImplicit false

namespace DnsResponderLookupAdditional

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- `addresses_of` is at row `i`. The additional section has the RRs `before`, which are the reply's rows from `first` up to `stop`, and
after them RRs of rows before `i`. -/
structure Adding (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (first stop : Usize)
    (before : List Dns.RR) (i : Nat) (L : Secs) : Prop where
  start : first.val = L.an.length + L.ns.length + optN rp
  length : stop.val = first.val + before.length
  rows : ∃ new, L.gl ++ L.ex = before ++ new ∧
    ∀ x ∈ new, ∃ j < i, ∃ inUse : j < (recordRows MI s).length, rrOf (octetsOf MI s) (recordRows MI s)[j] = some x

variable {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {first stop : Usize} {before : List Dns.RR} {i : Usize} {L : Secs}

theorem Adding.begin (built : Built MI s rp L) (bounds : Additionals rp first stop) :
    Adding MI s rp first stop (L.gl ++ L.ex) (0#usize).val L := by
  obtain ⟨_, _, at_⟩ := built
  exact ⟨by rw [at_.answers_len, at_.authorities_len]; exact bounds.start,
    by rw [List.length_append, at_.glue_len, at_.extra_len, bounds.length, Nat.add_assoc], [], (List.append_nil _).symm, nofun⟩

/-- A row goes by. -/
theorem Adding.pass {i' : Usize} (adding : Adding MI s rp first stop before i.val L) (step : i'.val = i.val + 1) :
    Adding MI s rp first stop before i'.val L :=
  have ⟨new, all, sources⟩ := adding.rows
  { adding with rows := ⟨new, all, fun x mem => have ⟨j, lt, row⟩ := sources x mem; ⟨j, by omega, row⟩⟩ }

/-- The RR `y` of the row goes to the end of the additional section. -/
theorem Adding.add {i' : Usize} (adding : Adding MI s rp first stop before i.val L) (step : i'.val = i.val + 1) {part : responder.resolve.Part}
    (additional : 2 ≤ rank part) (isOpen : L.Open part) {k : Nat} (moves : Moves MI k s rp s' rp') {inUse : i.val < (recordRows MI s).length}
    {y : Dns.RR} (row : rrOf (octetsOf MI s) (recordRows MI s)[i.val] = some y) : Adding MI s' rp' first stop before i'.val (L.add part y) := by
  obtain ⟨start, length, new, all, sources⟩ := adding.pass step
  have opt : optN rp' = optN rp := by unfold optN; rw [moves.opt]
  obtain ⟨_, _, rfl, -⟩ := moves.keeps
  have rows : (L.add part y).gl ++ (L.add part y).ex = before ++ (new ++ [y]) := by
    rw [← List.append_assoc, ← all]
    cases part with
    | Answer | Authority => simp [rank] at additional
    | Glue => simp [Secs.add, show L.ex = [] from isOpen]
    | Extra => simp [Secs.add]
  refine ⟨?_, length, _, rows, fun x mem => ?_⟩
  · rw [opt, start]
    cases part with
    | Answer | Authority => simp [rank] at additional
    | Glue | Extra => rfl
  · rcases List.mem_append.mp mem with mem | mem
    · exact sources x mem
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨i.val, by omega, inUse, row⟩

/-- `rrset_among` for the additional records from before. -/
theorem Adding.there (adding : Adding MI s rp first stop before i.val L) (law : DnsResponderArena.MemoryLawful MI) (built : Built MI s rp L)
    {row : responder.RecordRow} {y : Dns.RR} (held : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y) {b : Bool}
    (run : responder.resolve.Server.rrset_among MI s first stop row = ok b) : b = true ↔ ∃ x ∈ before, SameOwnerClassType x y := by
  obtain ⟨_, rows, at_⟩ := built
  obtain ⟨start, length, new, all, -⟩ := adding
  have total := congrArg List.length all
  have fit := at_.sections_fit
  rw [List.length_append, List.length_append, at_.glue_len, at_.extra_len] at total
  rw [at_.answers_len, at_.authorities_len] at start
  have flat : List.Forall₂ _ (_ ++ _) (L.gl ++ L.ex) := List.rel_append at_.glue_flat at_.extra_flat
  rw [← slice_append _ _ _ _ (by omega) (by omega), ← start, all, slice_append _ _ stop.val _ (by omega) (by omega)] at flat
  exact rrset_among_rfc law at_.stage_ref at_.sections_ref (by omega)
    (forall₂_split _ _ _ _ (by rw [List.slice_length]; simp only [Slice.length] at fit; omega) flat).1 held run

/-- An address that is in no RRset of the answer, nor of the additional section from before, is not in the reply. -/
theorem Adding.new (adding : Adding MI s rp first stop before i.val L) (law : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    (good : StoreGood MI config s) (built : Built MI s rp L) {t : Usize} {six : Bool} {cls : U16} {row : responder.RecordRow}
    (at_ : AddressesOf.At MI s t six cls i row true) {inUse : i.val < (recordRows MI s).length} {y : Dns.RR}
    (isRow : rrOf (octetsOf MI s) (recordRows MI s)[i.val] = some y)
    (answered : responder.resolve.Server.rrset_among MI s 0#usize rp.answers row = ok false)
    (there : responder.resolve.Server.rrset_among MI s first stop row = ok false) : ∀ x ∈ L.an ++ (L.gl ++ L.ex), ¬ Dns.SameRR x y := by
  obtain ⟨_, _, read, held⟩ := row_view MI law (good.toW MI none) i at_.lt
  obtain rfl := DnsEffect.Lib.ok_inj (at_.read.symm.trans read)
  obtain rfl := Option.some.inj (isRow.symm.trans held.rr)
  have address := addrRow_type (addrRow_of_test MI law good .Extra i at_.lt read at_.isWanted) inUse isRow y.name (by simp [rank])
  obtain ⟨new, all, sources⟩ := adding.rows
  intro x mem same
  rw [all] at mem
  rcases List.mem_append.mp mem with mem | mem
  · exact not_answered law built held answered x mem same.1
  rcases List.mem_append.mp mem with mem | mem
  · exact nomatch (adding.there law built held there).mpr ⟨x, mem, same.1.1, same.1.2.1, same.1.2.2.1⟩
  obtain ⟨j, lt, inUse', isRow'⟩ := sources x mem
  by_cases zone : (recordRows MI s)[j].zone = (recordRows MI s)[i.val].zone
  · exact DnsResponderLookupNoDup.nodup_rows MI good lt inUse zone isRow' isRow same
  -- only NS RRs are in two zones
  · obtain ⟨_, held'⟩ := good.rows _ (List.getElem_mem inUse')
    have isNs := (good.rrsets _ _ (zone_lt held') (zone_lt held) (fun is => zone (UScalar.eq_of_val_eq is)) x
      ((mem_zoneRRs MI s _ x).mpr ⟨j, inUse', rfl, isRow'⟩) y ((mem_zoneRRs MI s _ y).mpr ⟨i.val, inUse, rfl, isRow⟩) same.1).1
    rw [congrArg Fin.val same.1.2.2.1] at isNs
    rcases address with is | is <;> exact absurd (is.symm.trans isNs) (by decide)

end DnsResponderLookupAdditional
