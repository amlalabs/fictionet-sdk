import DnsEngine.Lemmas.Responder.Lookup.Exact.Dname
import DnsEngine.Lemmas.Responder.Lookup.Fields
import DnsEngine.Lemmas.Responder.Lookup.Full.Saying
import DnsEngine.Lemmas.Responder.Lookup.Once

/-! # `dname` fails only when too many records are demanded

A name below a DNAME gets the DNAME, and a CNAME to the name with the DNAME's owner replaced by its target (RFC 6672, section 3.2, step 3c). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderLookupNegative DnsResponderLookupExact
open DnsEffect.Responder.Resolve DnsEffect.Responder.Write

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat} {demand : Demand}
  {held : List Dns.RR} {L : Secs} {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {m : Dns.Name}

/-- The CNAME that `dname` makes for `m` goes in the answer. -/
theorem dname_tail_full (law : DnsResponderArena.MemoryLawful MI) (saying : Saying MI config most demand .Answer L s rp 0)
    (inv : AInv MI config held .Answer L.an s rp) {at_ len d : Usize} (named : NameIs MI s rp at_ len m)
    (unled : ∀ x ∈ L.an, x.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv x.name m) {inUse : d.val < (recordRows MI s).length} {y : Dns.RR}
    (rowOk : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) (recordRows MI s)[d.val] y) {t : Dns.Name} (data : y.rdata = .fields [] [t] [])
    (valid : t.Valid) (type : y.type.val = 39)
    (asked : Dns.Name.Valid (m.take (m.length - y.name.length) ++ t) → demand.answer (synthCname m y t)) {row : responder.RecordRow} {pre new : Usize}
    (shape : Dname.Shape MI s d at_ row pre) (newLen : new.val = pre.val + row.data_len.val) (fits : new.val ≤ responder.names.NAME_MAX.val)
    {r : core.result.Result responder.resolve.Step responder.resolve.Full} (tail : Dname.Tail MI s rp at_ len row pre new r s' rp') :
    Comes most demand (After MI config most demand s' rp') r := by
  have made := dname_tail MI law inv inUse rowOk data valid type named.1 named.2.1 named.2.2 shape newLen fits tail
  obtain ⟨rfl, st, octets, read⟩ := dname_prefix MI law saying.good (.refl MI 0 s) inUse rowOk data named.1 named.2.2 shape
  rw [DnsEffect.Responder.Names.NAME_MAX_val] at fits
  have split := congrArg List.length (flat_split m (m.length - y.name.length))
  rw [List.length_append, ← read.prefix_len] at split
  have validNew : Dns.Name.Valid (m.take (m.length - y.name.length) ++ t) := by
    refine valid_append (fun l mem => named.1.1 l (List.mem_of_mem_take mem)) valid.1 ?_
    have := read.target_len
    rw [flat_append, List.length_append, ← read.prefix_len]
    omega
  have due := saying.due.add (part := .Answer) saying.isOpen
    (.answer (asked validNew) fun x mem same => unled x mem ((congrArg Fin.val same.1.2.2.1).trans (fin16_val _ |>.trans CNAME_val)) same.1.1)
  have count := count_eq saying.built
  obtain ⟨size, stage, large⟩ := saying.room.stage
  have staged := saying.staged
  have few := saying.few
  have inStage : at_.val + m.flat.length ≤ rp.staged.val := by
    have := at_len (named.2.2 st read.view) (flat_pos m)
    simp only [wireOf, List.length_map, List.length_take] at this
    omega
  cases tail with
  | againFull again =>
    have := stage_again_refused MI law stage (by omega) again
    exact .full due fun _ => (by rw [all_add_length]; omega)
  | dataFull again put =>
    have keeps := (stage_again_moves MI law _ _ _ _ 0 (Nat.zero_le _) size stage again).1.keeps
    obtain ⟨octets, view, same⟩ := octets_ok MI law s
    have := congrArg List.length same
    rw [wireOf_length] at this
    have := rowOk.data
    have := saying.good.sizes.octets
    have stored : Stored MI s (recordRows MI s)[d.val].data (recordRows MI s)[d.val].data_len := ⟨octets, view, by simp only [Slice.length]; omega⟩
    refine .full due fun _ => ?_
    rw [all_add_length]
    by_contra room
    cases (stage_again_effect ..).mp again with
    | copied _ _ _ _ grown => cases (stage_octets_fits law (keeps.stageLen stage law) (stored.keeps keeps) (by simp only [grown]; omega) put).1
  | @pushed _ _ _ _ _ _ _ _ _ _ _ r again put _ _ _ push =>
    have keeps := (stage_again_moves MI law _ _ _ _ 0 (Nat.zero_le _) size stage again).1.keeps
    have keeps' := (stage_octets_moves MI law _ _ _ _ 0 (Nat.zero_le _) size (keeps.stageLen stage law) put).1.keeps
    have room := (saying.room.keeps law keeps).keeps law keeps'
    cases (stage_again_effect ..).mp again with
    | copied _ _ _ _ grown =>
    cases (stage_octets_effect ..).mp put with
    | copied _ _ _ grown' =>
    cases r with
    | Err =>
      have : most ≤ recordCount rp := (push_full law room.seats push).2
      exact .full due fun _ => (by rw [all_add_length]; omega)
    | Ok done =>
      cases done
      obtain ⟨staged', fewer⟩ := push_ok room.seats push
      have fewer : recordCount rp < most := fewer
      obtain ⟨step, is⟩ : ∃ step, dnameStep (.Ok ()) rp'.qtype rp.staged new = .Ok step := by dsimp only [dnameStep]; split <;> exact ⟨_, rfl⟩
      have made := (made step is).inv
      obtain ⟨L', built, -, isOpen, an⟩ := made.rows
      obtain rfl := open_unique (open_add _ saying.isOpen) isOpen an
      rw [is]
      refine .on (Saying.after ⟨made.good, room.keeps law (push_moves MI law _ _ _ _ 0 (Nat.zero_le _) push).keeps, built, isOpen, due, ?_, ?_⟩) <;>
        rw [all_add_length]
      · omega
      · rw [staged', grown', grown]; omega

/-- The DNAME is in the answer, which has no CNAME of `m` yet. -/
structure Unled (MI : responder.Memory M Z R B O S X) (config : responder.Config) (most : Nat) (demand : Demand) (held : List Dns.RR) (m : Dns.Name)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (L : Secs) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) :
    Prop where
  moves : Moves MI rp.staged.val s rp s' rp'
  saying : Saying MI config most demand .Answer L s' rp' 0
  inv : AInv MI config held .Answer L.an s' rp'
  unled : ∀ x ∈ L.an, x.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv x.name m

/-- A name below the DNAME `d`. The name was not followed before. -/
theorem dname_full (law : DnsResponderArena.MemoryLawful MI) (saying : Saying MI config most demand .Answer L s rp 0)
    (inv : AInv MI config held .Answer L.an s rp) {at_ len d : Usize} (named : NameIs MI s rp at_ len m)
    (unled : ∀ x ∈ L.an, x.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv x.name m) {inUse : d.val < (recordRows MI s).length}
    (kind : (recordRows MI s)[d.val].kind = responder.store.DNAME) {y : Dns.RR} (rr : rrOf (octetsOf MI s) (recordRows MI s)[d.val] = some y)
    (asked : demand.answer y)
    (leads : ∀ t, y.rdata = .fields [] [t] [] → Dns.Name.Valid (m.take (m.length - y.name.length) ++ t) → demand.answer (synthCname m y t))
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    (run : responder.resolve.Server.dname MI s rp d at_ len = ok (r, s', rp')) : Comes most demand (After MI config most demand s' rp') r := by
  have lt : d.val < s.records_len.val := recordRows_length MI (saying.good.toW MI none) ▸ inUse
  obtain ⟨_, _, read, rowOk⟩ := row_view MI law (saying.good.toW MI none) d lt
  obtain rfl := Option.some.inj (rr.symm.trans rowOk.rr)
  obtain ⟨t, data, valid, type⟩ := dname_target rowOk saying.good.sizes.octets kind
  -- the DNAME goes in the answer once
  have next {r : core.result.Result Usize responder.resolve.Full} {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
      (new : ∀ x ∈ L.an, ¬ Dns.SameRR x y) (add : responder.resolve.Server.add MI s rp .Answer d .Own = ok (r, s1, rp1)) :
      Comes most demand (fun _ => ∃ L', Unled MI config most demand held m s rp L' s1 rp1) r := by
    have := owner_short rowOk
    have := target_short rowOk saying.good.sizes.octets valid (by simp [data, Dns.flatRData])
    cases saying.add law le_rfl (owner := .Own) (m := y.name) (extra' := 0) read rowOk lt (fun _ _ is => nomatch is) (.answer asked new)
      (by simp only [ownerLen]; omega) (Nat.zero_le _) add with
    | full due many => exact .full due many
    | on one =>
      obtain ⟨moves, next⟩ := one
      refine .on ⟨_, moves, next, ?_, ?_⟩
      · obtain ⟨good, same⟩ := keeps_good MI moves.keeps saying.good
        obtain ⟨L', built, allFrom, -⟩ := inv.rows
        obtain rfl := built_unique saying.built built
        exact .ofRows good (same ▸ inv.data)
          ⟨next.built, allFrom_add allFrom (.inl ⟨y, inv.data ▸ held_of_row MI s _ inUse rr, rfl⟩) (by simp [rank]), next.isOpen, rfl⟩
      · simp only [Secs.add, List.mem_append, List.mem_singleton]
        rintro x (mem | rfl) isCname
        · exact unled x mem isCname
        · exact absurd (type.symm.trans isCname) (by decide)
  have once {r : core.result.Result Unit responder.resolve.Full} {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
      (run : responder.resolve.Server.add_once MI s rp rp.answers d = ok (r, s1, rp1)) :
      Comes most demand (fun _ => ∃ L', Unled MI config most demand held m s rp L' s1 rp1) r := by
    obtain ⟨_, _, built⟩ := saying.built
    cases DnsResponderLookupNoDup.add_once_adds law saying.good saying.built List.prefix_rfl built.answers_len read rowOk run with
    | present => exact .on ⟨L, .refl MI s rp le_rfl, saying, inv, unled⟩
    | added new add =>
      cases next new add with
      | on one => exact .on one
    | full new add =>
      cases next new add with
      | full due many => exact .full due many
  cases (dname_effect ..).mp run with
  | onceFull added =>
    cases once added with
    | full due many => exact .full due many
  | long added =>
    cases once added with
    | on one =>
      obtain ⟨_, one⟩ := one
      exact .on (one.saying.ends (Nat.zero_le _))
  | short added shape newLen fits tail =>
    cases once added with
    | on one =>
      obtain ⟨_, moves, saying, inv, unled⟩ := one
      have named := named.moves moves law
      obtain ⟨_, _, rfl, -⟩ := moves.keeps
      exact dname_tail_full law saying inv named unled rowOk data valid type (leads t data) shape newLen fits tail

end DnsResponderFull
