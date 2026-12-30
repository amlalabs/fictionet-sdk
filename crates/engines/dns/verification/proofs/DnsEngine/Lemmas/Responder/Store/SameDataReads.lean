import DnsEngine.Lemmas.Responder.Store.SameDataTrue

/-! # Octets that are the same data as an RDATA are an RDATA

`same_data` finds octets the same as the good RDATA of a held record. Then
they are a good RDATA of that TYPE too, with nothing after its end
(`same_data_reads`). So `add_record` accepts no bad data as held already. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore

namespace DnsResponderLookupExact

/-- Octets that `same_name` finds the same as a valid name are a valid name of the same length. -/
theorem same_name_at {x y : Slice U8} {a b : Usize} {n : Dns.Name} (valid : n.Valid)
    (atX : Dns.Wire.At (wireOf x.val) a.val n.flat) (same : zones.same_name x a y b = ok true) :
    ∃ m : Dns.Name, m.Valid ∧ m.flat.length = n.flat.length ∧ Dns.Wire.At (wireOf y.val) b.val m.flat := by
  obtain ⟨rest, hx⟩ := drop_of_at' atX
  obtain ⟨m, rest', labels, length, hy⟩ :=
    DnsEngineNames.same_name_reads x y n a b rest valid.1 hx ((DnsEffect.Zones.same_name_effect ..).mp same)
  exact ⟨m, ⟨labels, length ▸ valid.2⟩, by simp only [Dns.Wire.length_flat, length],
    rest', by rw [wireOf, ← List.map_drop]; exact hy⟩

/-- Where `name_end` puts the end of a valid name. -/
theorem name_end_val {x : Slice U8} {a e : Usize} {n : Dns.Name} (valid : n.Valid)
    (at_ : Dns.Wire.At (wireOf x.val) a.val n.flat) (read : zones.name_end x a = ok e) :
    e.val = a.val + n.flat.length := by
  have inside := Dns.Wire.at_length at_ (List.length_pos_iff.mp (flat_pos n))
  have most := x.property
  obtain ⟨e', read', val⟩ := name_end_at x a n valid at_ (by simp only [wireOf, List.length_map] at inside; omega)
  rw [read, ok.injEq] at read'
  exact read' ▸ val

/-- The data `q` that `same_data` finds the same as the RDATA `rx` is an RDATA of that TYPE. An SOA is never asked about. -/
theorem same_data_reads {kind : U16} (notSoa : kind ≠ responder.store.SOA) (c : Nat) {x y : Slice U8}
    {a alen b blen : Usize} {rx : Dns.RData} {q : Dns.Bytes} (fits : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val c) rx)
    (atX : Dns.Wire.At (wireOf x.val) a.val (Dns.flatRData rx)) (lengthX : alen.val = (Dns.flatRData rx).length)
    (atY : Dns.Wire.At (wireOf y.val) b.val q) (lengthY : blen.val = q.length)
    (h : responder.store.same_data kind x a alen y b blen = ok true) :
    ∃ ry, Dns.Wire.RData.Fits (Dns.rdataFormat kind.val c) ry ∧ q = Dns.flatRData ry := by
  cases (DnsEffect.Responder.Store.same_data_effect kind x a alen y b blen true).mp h with
  | compare length compared =>
  have whole : ∀ {p}, p.length = (Dns.flatRData rx).length → Dns.Wire.At (wireOf y.val) b.val p → q = p :=
    fun one atP => eq_of_octets atY atP (by rw [← lengthY, ← length, lengthX, one]) (fun _ _ => rfl)
  cases compared with
  | oneName oneName same =>
    obtain ⟨C, -, flat, form, good⟩ := name_format kind.val c (one_name_kind oneName)
    obtain ⟨n, rfl, valid⟩ := form rx fits
    rw [flat] at atX whole
    obtain ⟨m, validM, one, atM⟩ := same_name_at valid atX same
    exact ⟨C m, good m validM, by rw [flat]; exact whole one atM⟩
  | twoNames oneName soa same =>
    cases (DnsEffect.Responder.Store.same_two_names_effect kind x a alen y b blen true).mp same with
    | soa _ _ notMinfo => simp [notSoa, notMinfo] at soa
    | minfo first second isMinfo =>
      subst isMinfo
      obtain ⟨rfl, valid, valid'⟩ := minfo_form fits
      obtain ⟨atX, atX'⟩ := Dns.Wire.at_append.mp atX
      cases second with
      | mk endA endB test =>
        obtain ⟨m, validM, one, atM⟩ := same_name_at valid atX first
        rw [← name_end_val valid atX endA] at atX'
        obtain ⟨m', validM', one', atM'⟩ := same_name_at valid' atX' test
        rw [name_end_val validM atM endB] at atM'
        exact ⟨.minfo m m', by rw [show (14#u16).val = 14 from rfl, rdataFormat_minfo]; exact ⟨validM, validM'⟩,
          whole (by simp only [Dns.flatRData, List.length_append, one, one']) (Dns.Wire.at_append.mpr ⟨atM, atM'⟩)⟩
  | mx oneName notSoa isMx same =>
    subst isMx
    rw [DnsEffect.Responder.Store.MX_val] at fits ⊢
    obtain ⟨p, n, rfl, valid⟩ := mx_shape fits
    obtain ⟨atP, atN⟩ := Dns.Wire.at_append.mp atX
    have two : (Dns.beBytes 2 p.val).length = 2 := Dns.Wire.length_beBytes 2 p.val
    have some_ := flat_pos n
    simp only [Dns.flatRData, List.length_append, two] at lengthX
    cases (DnsEffect.Responder.Store.same_mx_effect x a alen y b blen true).mp same with
    | short short => simp only [Bool.or_eq_true, decide_eq_true_eq] at short; scalar_tac
    | names _ pref agree nameA nameB same =>
      rw [two, show a.val + 2 = _ from (add_val nameA).symm] at atN
      obtain ⟨m, validM, one, atM⟩ := same_name_at valid atN same
      rw [add_val nameB] at atM
      have atTwo := (Dns.Wire.at_append.mp ((q.take_append_drop 2).symm ▸ atY)).1
      have first : Dns.beBytes 2 p.val = q.take 2 :=
        eq_of_octets atP atTwo (by rw [two, List.length_take]; scalar_tac) fun j hj => pref_agree pref agree j (two ▸ hj)
      exact ⟨.mx p m, by rw [rdataFormat_mx]; exact validM,
        whole (by simp only [Dns.flatRData, List.length_append, one]) (Dns.Wire.at_append.mpr ⟨first ▸ atTwo, by rw [two]; exact atM⟩)⟩
  | octets _ _ _ same =>
    obtain ⟨-, agree⟩ := same_octets_true x y a alen b blen same
    exact ⟨rx, fits, (eq_of_octets atX atY (by rw [← lengthX, length, lengthY]) fun j hj => agree j (lengthX ▸ hj)).symm⟩

end DnsResponderLookupExact
