import DnsEngine.Effect.Responder.Store.DnameAtCut
import DnsEngine.Effect.Responder.Store.DelegationOk
import DnsEngine.Effect.Responder.Store.CutPartner
import DnsEngine.Lemmas.Responder.Store.AddZone3
import DnsEngine.Lemmas.Responder.Takes.Encodable

/-! # The checks of a record pass

`Bare` is a server with one zone and nothing in it but the SOA and NS records of its origin. A record of the origin passes every check of
`add_record` when its TYPE is not there yet. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsEffect.Responder.Store

set_option autoImplicit false

namespace DnsResponderTakes

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- `s` has one zone, of the CLASS `cls` at the name `n`, with its SOA and NS records alone. -/
structure Bare (n : Dns.Name) (cls : U16) (s : responder.Server M Z R B O S X) : Prop where
  good : ∃ w config, StoreGoodW MI w config s
  one : OnlyZone MI s n cls
  unblocked : s.blocked_len.val = 0

/-- Record row `i` of such a server: `row`, which reads as the RR `y`. -/
structure Row (s : responder.Server M Z R B O S X) (n : Dns.Name) (i : Usize) (row : responder.RecordRow) (y : Dns.RR) : Prop where
  read : responder.store.Server.record MI s i = ok row
  ok : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y
  mem : y ∈ zoneRRs MI s 0
  zone : row.zone = 0#usize
  type : y.type.val = row.kind.val
  kind : row.kind = responder.store.SOA ∨ row.kind = responder.store.NS ∧ y.name = n

/-- The zone row of such a server, and the octets its origin is read from. -/
structure Apex (s : responder.Server M Z R B O S X) (n : Dns.Name) (cls : U16) (zr : responder.ZoneRow) (o : Slice U8) : Prop where
  read : responder.store.Server.zone MI s 0#usize = ok zr
  cls : zr.class = cls
  octets : responder.store.Server.octets MI s = ok o
  origin : ∃ rest, (o.val.drop zr.origin.val).map (fun c : U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest

variable {MI} {n : Dns.Name} {cls : U16} {s : responder.Server M Z R B O S X}

theorem Bare.row (bare : Bare MI n cls s) (hlaw : DnsResponderArena.MemoryLawful MI) (i : Usize) (lt : i.val < s.records_len.val) :
    ∃ row y, Row MI s n i row y := by
  obtain ⟨w, config, good⟩ := bare.good
  obtain ⟨inside, y, read, rowOk⟩ := row_view MI hlaw good i lt
  have zone := zone_lt rowOk
  rw [bare.one.one] at zone
  have mem : y ∈ zoneRRs MI s 0 := (mem_zoneRRs MI s 0 y).mpr ⟨i.val, inside, by omega, rowOk.rr⟩
  have type : y.type.val = ((recordRows MI s)[i.val]).kind.val := by rw [(rrOf_fields rowOk.rr).1, fin16_val]
  refine ⟨_, y, { read, ok := rowOk, mem, zone := UScalar.eq_of_val_eq (by simp; omega), type, kind := ?_ }⟩
  refine (bare.one.rrs y mem).imp (fun soa => ?_) (And.imp_left fun ns => ?_)
  · exact UScalar.eq_of_val_eq (by rw [← type, soa, DnsEffect.Responder.Store.SOA_val]; rfl)
  · exact UScalar.eq_of_val_eq (by rw [← type, ns, DnsEffect.Responder.Store.NS_val]; rfl)

theorem Bare.apex (bare : Bare MI n cls s) (hlaw : DnsResponderArena.MemoryLawful MI) : ∃ zr o, Apex MI s n cls zr o := by
  obtain ⟨w, config, good⟩ := bare.good
  obtain ⟨zr, view⟩ := zone_origin MI hlaw good 0#usize (by rw [bare.one.one]; exact Nat.one_pos)
  obtain ⟨o, octets, wire⟩ := octets_ok MI hlaw s
  have same := view.cls.symm.trans bare.one.cls
  exact ⟨zr, o, { read := view.read, cls := UScalar.eq_of_val_eq (congrArg Fin.val same), octets,
                  origin := ⟨_, bare.one.origin ▸ drop_of_nameAt o wire view.origin⟩ }⟩

/-- A TYPE that no RR of the zone has is the TYPE of no row. -/
theorem Row.kind_ne {i : Usize} {row : responder.RecordRow} {y : Dns.RR} {kind : U16} (at_ : Row MI s n i row y)
    (new : ∀ r ∈ zoneRRs MI s 0, r.type.val ≠ kind.val) : row.kind ≠ kind :=
  fun same => new y at_.mem (at_.type.trans (congrArg UScalar.val same))

variable {x : Slice U8} {kind : U16}

/-- The record's checks, for a name `x` that is `n`. -/
structure Passes (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (cls : U16) (x : Slice U8) (kind : U16) (ttl : U32)
    (data : Slice U8) : Prop where
  record : responder.store.Server.record_ok MI s 0#usize x kind ttl data = ok (.Ok ())
  partner : responder.store.Server.cut_partner MI s 0#usize x kind = ok (.Ok none)
  cuts : responder.store.Server.delegation_ok MI s 0#usize x kind = ok (.Ok ())
  held : responder.store.Server.held MI s 0#usize x kind data = ok false

theorem Bare.passes (bare : Bare MI n cls s) (hlaw : DnsResponderArena.MemoryLawful MI) (valid : n.Valid) (wire : wireOf x.val = n.flat)
    (type : kind = responder.store.A ∨ kind = responder.store.NS) (new : ∀ r ∈ zoneRRs MI s 0, r.type.val ≠ kind.val) {ttl : U32}
    (ttl_lt : ttl.val < 2 ^ 31) (data : Slice U8) : Passes MI s cls x kind ttl data := by
  have rows := bare.row hlaw
  obtain ⟨zr, o, apex⟩ := bare.apex hlaw
  obtain ⟨rest, origin⟩ := apex.origin
  obtain ⟨w, config, good⟩ := bare.good
  have here : (x.val.drop (0#usize).val).map (fun c : U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by simpa [wireOf] using wire
  have count : s.records_len.val ≤ Usize.max := by scalar_tac
  have notDname : ¬ kind = responder.store.DNAME := by rcases type with rfl | rfl <;> simp [A_eq, NS_eq, DNAME_eq]
  have notDs : ¬ kind = responder.store.DS := by rcases type with rfl | rfl <;> simp [A_eq, NS_eq, DS_eq]
  have none_of (other : U16) (soa : other ≠ responder.store.SOA) (ns : other ≠ responder.store.NS) {i : Usize} {row : responder.RecordRow}
      {y : Dns.RR} (at_ : Row MI s n i row y) : row.kind ≠ other := by
    rintro rfl; rcases at_.kind with h | ⟨h, _⟩ <;> contradiction
  obtain ⟨below, below_run, is_below⟩ := DnsEngineNames.zones_below_rfc x o 0#usize zr.origin n n _ _ valid valid here origin
  obtain rfl : below = true := is_below.mpr (below_refl n)
  obtain ⟨same, same_run, is_same⟩ := DnsEngineNames.zones_same_name_rfc o x zr.origin 0#usize n n _ _ valid valid origin here
  obtain rfl : same = true := is_same.mpr (eqv_refl n)
  obtain ⟨strict, strict_run, is_strict⟩ := DnsResponderNames.strictly_below_rfc x o 0#usize zr.origin n n _ _ valid valid here origin
  obtain rfl : strict = false := Bool.eq_false_iff.mpr fun h => (is_strict.mp h).2 (eqv_refl n)
  -- no CNAME or DNAME is there
  have first (other : U16) (soa : other ≠ responder.store.SOA) (ns : other ≠ responder.store.NS) :
      responder.store.Server.first_at MI s 0#usize x 0#usize (some other) = ok none := by
    refine (first_at_effect MI s 0#usize x 0#usize (some other) none).mpr (Scan.of_all count (fun i lt => ?_) _ _ le_rfl)
    obtain ⟨row, y, at_⟩ := rows i lt
    obtain ⟨_, _, b, owned⟩ := owned_by_row MI hlaw good i lt x 0#usize n _ valid here
    exact .miss at_.read at_.zone owned.owned (by simp [kindMatch, none_of other soa ns at_])
  have rules : responder.store.Server.rules_ok MI s 0#usize x kind = ok (.Ok ()) := by
    refine (rules_ok_effect MI s 0#usize x kind _).mpr (.pass ?_ (.notDname notDname) (.free ?_ ?_ (first _ ?_ ?_)) (.notNxt ?_))
    · refine (dname_above_effect MI s 0#usize x 0#usize none).mpr (Scan.of_all count (fun i lt => ?_) _ _ le_rfl)
      obtain ⟨row, y, at_⟩ := rows i lt
      exact .other at_.read (by simp [none_of responder.store.DNAME (by simp [DNAME_eq, SOA_eq]) (by simp [DNAME_eq, NS_eq]) at_])
    · rcases type with rfl | rfl <;> simp [A_eq, NS_eq, CNAME_eq]
    · rw [DnsEffect.Responder.Store.beside_cname_eq]; rcases type with rfl | rfl <;> simp [besideCnameB, A_eq, NS_eq, NXT_eq]
    · simp [CNAME_eq, SOA_eq]
    · simp [CNAME_eq, NS_eq]
    · rcases type with rfl | rfl <;> simp [A_eq, NS_eq, NXT_eq]
  have delegating : responder.store.Server.delegating MI s 0#usize = ok none := by
    refine (delegating_effect MI s 0#usize none).mpr ⟨zr, apex.read, Scan.of_all count (fun i lt => ?_) _ _ le_rfl⟩
    obtain ⟨row, y, at_⟩ := rows i lt
    exact .other at_.read (by simp [at_.zone])
  have held : responder.store.Server.held MI s 0#usize x kind data = ok false := by
    refine (held_effect ..).mpr (Scan.of_all count (fun i lt => ?_) _ _ le_rfl)
    obtain ⟨row, y, at_⟩ := rows i lt
    exact .other at_.read (by simp [at_.kind_ne new])
  refine { record := ?_, partner := ?_, cuts := ?_, held }
  · refine (record_ok_effect MI s 0#usize x kind ttl data _).mpr
      (.ttl (.mk (storable_eq kind) ?_) (.mk apex.read apex.octets below_run) ?_ (.new held rules) ((ttl_ok_effect ..).mpr
        ⟨0#u16, (covered_effect ..).mpr (.other ?_), Scan.of_all count (fun i lt => ?_) _ _ le_rfl⟩))
    · have : ¬ ttl ≥ 2147483648#u32 := by scalar_tac
      rcases type with rfl | rfl <;> simp [storableB, A_eq, NS_eq, SOA_eq, this]
    · obtain ⟨blocked, view⟩ := ref_ok hlaw.blocked s.arenas.blocked
      exact (is_blocked_effect ..).mpr ⟨blocked, view, .done (by simp [bare.unblocked])⟩
    · rcases type with rfl | rfl <;> simp [A_eq, NS_eq]
    · obtain ⟨row, y, at_⟩ := rows i lt
      exact .other at_.read (by simp [at_.kind_ne new])
  · obtain ⟨labels, labels_run, _⟩ := DnsEngineNames.zones_labels_rfc o zr.origin n _ valid origin
    have zones : s.zones_len.val = 1 := by rw [← zoneRows_length MI good]; exact bare.one.one
    have best : responder.store.Server.best_zone MI s x 0#usize zr.class = ok (some 0#usize) :=
      (best_zone_effect ..).mpr (.next (i1 := 1#usize) (by simp [zones]) (.better apex.read rfl apex.octets below_run labels_run rfl) rfl
        (.done (by simp [zones])))
    have found := CutPartner.Found.mk apex.read best apex.octets
    refine (cut_partner_effect ..).mpr ?_
    rcases type with rfl | rfl
    · exact .own found (by simp) same_run (by simp [A_eq, NS_eq])
    · exact .apexNs found (by simp) same_run (by simp) delegating
  · have cut : responder.store.Server.cut_of MI s 0#usize x 0#usize = ok none := by
      refine (cut_of_effect ..).mpr ⟨zr, apex.read, Fold.of_all count (fun i lt => ?_) _ _ le_rfl⟩
      obtain ⟨row, y, at_⟩ := rows i lt
      rcases at_.kind with soa | ⟨ns, rfl⟩
      · exact .other at_.read (by simp [soa, SOA_eq, NS_eq])
      · obtain ⟨o', octets, wire'⟩ := octets_ok MI hlaw s
        obtain rfl : o' = o := ok.injEq .. |>.mp (octets.symm.trans apex.octets)
        have owner := drop_of_nameAt o' wire' at_.ok.owner
        obtain ⟨above, above_run, is_above⟩ := DnsResponderNames.strictly_below_rfc o' o' row.owner zr.origin _ _ _ _ valid valid owner origin
        obtain rfl : above = false := Bool.eq_false_iff.mpr fun h => (is_above.mp h).2 (eqv_refl _)
        obtain ⟨_, owner_run, _⟩ := DnsEngineNames.zones_below_rfc x o' 0#usize row.owner _ _ _ _ valid valid here owner
        exact .notCut at_.read (by simp [at_.zone, ns]) octets above_run owner_run (by simp)
    have is_cut := (is_cut_effect ..).mpr (.noCut cut)
    have ds : responder.store.Server.ds_below MI s 0#usize x = ok false := by
      refine (ds_below_effect ..).mpr (Scan.of_all count (fun i lt => ?_) _ _ le_rfl)
      obtain ⟨row, y, at_⟩ := rows i lt
      exact .other at_.read (by simp [none_of responder.store.DS (by simp [DS_eq, SOA_eq]) (by simp [DS_eq, NS_eq]) at_])
    refine (delegation_ok_effect ..).mpr ?_
    by_cases ns : kind = responder.store.NS
    · exact .nsOk ((dname_at_cut_effect ..).mpr (.asked (.inl ⟨ns, rfl⟩) apex.read apex.octets strict_run
        (first responder.store.DNAME (by simp [DNAME_eq, SOA_eq]) (by simp [DNAME_eq, NS_eq]))))
        is_cut (by simp [notDs]) ns (.mk apex.read apex.octets strict_run ds) (by simp)
    · exact .other ((dname_at_cut_effect ..).mpr (.free ns notDname)) is_cut (by simp [notDs]) ns

end DnsResponderTakes
