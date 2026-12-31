import DnsEngine.Effect.Responder.Resolve.Addresses
import DnsEngine.Effect.Responder.Resolve.AddressesOf
import DnsEngine.Effect.Responder.Resolve.Negative
import DnsEngine.Effect.Responder.Resolve.Referral
import DnsEngine.Effect.Responder.Store.CutOf
import DnsEngine.Lemmas.Responder.Lookup.RRSets
import DnsEngine.Lemmas.Responder.Lookup.Referral.Rows

/-! # The sections of a complete answer, at its last name

`Server::follow` adds to the authority and additional sections only at the
name that completes the answer, from a reply with nothing past the answer
section: `negative` puts the zone's SOA in the authority section (RFC 2308
2.1, 2.2); `additional` the addresses of the answer's targets (RFC 1034
4.3.2 step 6, RFC 3596 3); `referral` the cut's NS RRs and the addresses of
their targets (RFC 1034 4.3.2 step 3b, RFC 9471 3.1). Every other branch
leaves the answer section alone.

* `Shape`: what the sections hold in each of those cases.
* `Fin`: every `Secs` the reply's rows stand for has a `Shape`, and with an
  authority RR the answer section the last name started from.
* `one_name_fin`: the name that completes the answer ends in a `Fin` reply. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
open DnsResponderLookupRRSets (AnSep anSep_add not_answered)
open DnsResponderLookupReferral (RefAddr)

namespace DnsResponderLookupTail


variable {M Z R B O S X : Type}

/-! ## Readers and builders by name

The facts other files state as `∧`/`∃` chains, read and built here by name. -/

/-- `add_built` on an `add` that added row `i`. -/
theorem added_at (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (rp : responder.write.Reply) (L : Secs)
    (part : responder.resolve.Part) (i : Usize) (owner : responder.resolve.Owner) (m : Dns.Name)
    (hi : i.val < s.records_len.val) (hb : Built MI s rp L) (hopen : L.Open part)
    (hown : ∀ a l, owner = .Staged a l → m.Valid ∧ l.val = m.flat.length ∧
      ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a.val m.flat)
    {d : Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.add MI s rp part i owner = ok (.Ok d, s', rp')) :
    ∃ (hil : i.val < (recordRows MI s).length) (y : Dns.RR), AddedAt MI s s' rp' L part owner m i d hil y :=
  (add_built MI hlaw hg rp L part i owner m hi hb hopen hown h).on_ok d rfl

/-- What `add` keeps, read off `AddInv.on_ok`. -/
structure AddOk (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (part : responder.resolve.Part) (s s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply)
    (i d : Usize) (hil : i.val < (recordRows MI s).length) (y : Dns.RR) : Prop where
  inv : Inv MI config held part s' rp'
  rr : rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y
  staged : d.val + ((recordRows MI s)[i.val]'hil).data_len.val = rp'.staged.val
  data : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s'.arenas.stage = ok st →
    Dns.Wire.At (wireOf (st.val.take rp'.staged.val)) d.val (Dns.flatRData y.rdata)

theorem add_ok {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {part : responder.resolve.Part} {i : Usize} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {r : core.result.Result Usize responder.resolve.Full}
    (h : AddInv MI config held part i s s' rp rp' r) (d : Usize) (hr : r = .Ok d) :
    ∃ (hil : i.val < (recordRows MI s).length) (y : Dns.RR), AddOk MI config held part s s' rp' i d hil y := by
  obtain ⟨I1, added⟩ := h.on_ok d hr
  match added with
  | .mk (hil := hil) (y := y) (rr := hy) (data_end := hd) (data_at := hat) =>
    exact ⟨hil, y, { inv := I1, rr := hy, staged := hd, data := hat }⟩

/-- An NS row of a referral, by name. -/
structure NsAt (rows : List responder.RecordRow) (o : Dns.Bytes) (z : Usize) (on : Dns.Name) (x : Dns.RR)
    (j : Nat) (hj : j < rows.length) : Prop where
  zone : (rows[j]'hj).zone = z
  kind : (rows[j]'hj).kind = responder.store.NS
  rr : rrOf o (rows[j]'hj) = some x
  owner : Dns.Name.Equiv x.name on

theorem nsAt_mk {rows : List responder.RecordRow} {o : Dns.Bytes} {z : Usize} {on : Dns.Name} {x : Dns.RR}
    {j : Nat} {hj : j < rows.length}
    (h : (rows[j]'hj).zone = z ∧ (rows[j]'hj).kind = responder.store.NS ∧ rrOf o (rows[j]'hj) = some x ∧
      Dns.Name.Equiv x.name on) : NsAt rows o z on x j hj := by
  obtain ⟨hz, hk, hr, he⟩ := h
  exact { zone := hz, kind := hk, rr := hr, owner := he }

theorem ns_at {rows : List responder.RecordRow} {o : Dns.Bytes} {z : Usize} {on : Dns.Name} {x : Dns.RR}
    (h : DnsResponderLookupReferral.NsRow rows o z on x) : ∃ j, ∃ hj : j < rows.length, NsAt rows o z on x j hj := by
  obtain ⟨j, hj, hrest⟩ := h
  exact ⟨j, hj, nsAt_mk hrest⟩

/-- What `referral_ref` says the sections hold, by name. -/
structure RefSecs (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (rows : List responder.RecordRow) (o : Dns.Bytes) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (A : List Dns.RR) (z : Usize) (on : Dns.Name) (N G E : List Dns.RR) : Prop where
  state : DnsResponderLookupReferral.RState MI config held rows o s rp ⟨A, N, G, E⟩
  ns : ∀ x ∈ N, DnsResponderLookupReferral.NsRow rows o z on x
  glue : ∀ y ∈ G, RefAddr .Glue N y
  extra : ∀ y ∈ E, RefAddr .NotGlue N y

theorem refSecs_mk {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {rows : List responder.RecordRow} {o : Dns.Bytes} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {A : List Dns.RR} {z : Usize} {on : Dns.Name} {N G E : List Dns.RR}
    (h : DnsResponderLookupReferral.RState MI config held rows o s rp ⟨A, N, G, E⟩ ∧
      (∀ x, x ∈ N ↔ DnsResponderLookupReferral.NsRow rows o z on x) ∧
      (∀ y ∈ G, RefAddr .Glue N y) ∧ (∀ y ∈ E, RefAddr .NotGlue N y)) :
    RefSecs MI config held rows o s rp A z on N G E := by
  obtain ⟨hS, hN, hG, hE⟩ := h
  exact { state := hS, ns := fun x => (hN x).mp, glue := hG, extra := hE }

theorem ref_secs {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {rows : List responder.RecordRow} {o : Dns.Bytes} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {A : List Dns.RR} {z : Usize} {on : Dns.Name}
    (h : ∃ N G E, DnsResponderLookupReferral.RState MI config held rows o s rp ⟨A, N, G, E⟩ ∧
      (∀ x, x ∈ N ↔ DnsResponderLookupReferral.NsRow rows o z on x) ∧
      (∀ y ∈ G, RefAddr .Glue N y) ∧ (∀ y ∈ E, RefAddr .NotGlue N y)) :
    ∃ N G E, RefSecs MI config held rows o s rp A z on N G E := by
  obtain ⟨N, G, E, h4⟩ := h
  exact ⟨N, G, E, refSecs_mk h4⟩


/-- A referral's sections: NS RRs of one owner `on`, glue and other
addresses of their targets (`RefAddr`), of no answer RR's RRSet. -/
structure RefShape (L : Secs) (on : Dns.Name) : Prop where
  ns : ∀ x ∈ L.ns, x.type.val = Dns.RRType.ns ∧ Dns.Name.Equiv x.name on
  glue : ∀ y ∈ L.gl, RefAddr .Glue L.ns y
  extra : ∀ y ∈ L.ex, RefAddr .NotGlue L.ns y
  an_sep : AnSep L

/-- The sections of a complete answer: nothing in the authority section or
the glue, and the other addresses, of no answer RR's RRSet, only with an
answer; or nothing past the authority section, which holds SOA RRs; or a
referral: NS RRs of one owner `on`, glue and other addresses of their
targets (`RefAddr`), of no answer RR's RRSet. -/
def Shape (L : Secs) : Prop :=
  (L.ns = [] ∧ L.gl = [] ∧ AnSep L ∧ (L.ex ≠ [] → L.an ≠ [])) ∨
  (L.gl = [] ∧ L.ex = [] ∧ ∀ x ∈ L.ns, x.type.val = Dns.RRType.soa) ∨
  (∃ on : Dns.Name, RefShape L on)

/-- The rows of `rp` stand only for RRs with answer section `A`. -/
def AnIs (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (A : List Dns.RR) : Prop :=
  ∀ L, Built MI s rp L → L.an = A

theorem AnIs.head {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {A : List Dns.RR} (h : AnIs MI s rp A) (c : U16) (a b : Bool) :
    AnIs MI s { rp with rcode := c, aa := a, blocked := b } A := fun L hb => h L (hb.withHead rfl rfl rfl rfl rfl rfl)

/-- The glue and other addresses are RRs of `H`, and so are the authority
RRs unless there is at most one. -/
def Tl (H : List Dns.RR) (L : Secs) : Prop :=
  (∀ x ∈ L.gl ++ L.ex, x ∈ H) ∧ (L.ns.length ≤ 1 ∨ ∀ x ∈ L.ns, x ∈ H)

/-- Whatever RRs the rows of `rp` stand for have a `Shape`, and, with an
authority RR, the answer section `A` of the reply the last name started
from; past the answer section they are RRs of `H` (`Tl`). -/
def Fin (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (A H : List Dns.RR) : Prop :=
  ∀ L, Built MI s rp L → Shape L ∧ (L.ns ≠ [] → L.an = A) ∧ Tl H L

/-- The sections of a complete answer with nothing in the authority section
or the glue. -/
theorem answer_parts {L : Secs} (hn : L.ns = []) (hg : L.gl = []) (hs : AnSep L) (he : L.ex ≠ [] → L.an ≠ []) :
    L.ns = [] ∧ L.gl = [] ∧ AnSep L ∧ (L.ex ≠ [] → L.an ≠ []) := ⟨hn, hg, hs, he⟩

theorem shape_answer {L : Secs} (hn : L.ns = []) (hg : L.gl = []) (hs : AnSep L)
    (he : L.ex ≠ [] → L.an ≠ []) : Shape L := Or.inl (answer_parts hn hg hs he)

theorem soa_parts {L : Secs} (hg : L.gl = []) (he : L.ex = []) (hs : ∀ x ∈ L.ns, x.type.val = Dns.RRType.soa) :
    L.gl = [] ∧ L.ex = [] ∧ ∀ x ∈ L.ns, x.type.val = Dns.RRType.soa := ⟨hg, he, hs⟩

theorem shape_soa {L : Secs} (hg : L.gl = []) (he : L.ex = []) (hs : ∀ x ∈ L.ns, x.type.val = Dns.RRType.soa) :
    Shape L := Or.inr (Or.inl (soa_parts hg he hs))

theorem shape_ref {L : Secs} {on : Dns.Name} (h : RefShape L on) : Shape L := Or.inr (Or.inr ⟨on, h⟩)

/-- One `Secs` of a `Fin` reply. -/
theorem fin_at {L : Secs} {A H : List Dns.RR} (hs : Shape L) (ha : L.ns ≠ [] → L.an = A) (ht : Tl H L) :
    Shape L ∧ (L.ns ≠ [] → L.an = A) ∧ Tl H L := ⟨hs, ha, ht⟩

theorem fin_done {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {A H : List Dns.RR} {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    (h : Fin MI s rp A H) : r = .Ok .Done → Fin MI s rp A H := fun _ => h

theorem fin_res {Q : Prop} {r : core.result.Result Never responder.resolve.Full}
    {r1 : core.result.Result responder.resolve.Step responder.resolve.Full}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _
      (core.convert.FromSame responder.resolve.Full) r = ok r1) : r1 = .Ok .Done → Q := by
  obtain ⟨e, rfl⟩ := from_residual_err h
  exact fun h => by cases h

/-- A reply with nothing past the answer section. -/
theorem fin_answer {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {A : List Dns.RR} (hI : Inv MI config held .Answer s rp) : Fin MI s rp A held := by
  obtain ⟨L, hr⟩ := hI.rows
  have hb := hr.built; have ho := hr.isOpen
  intro L' hb'
  rw [← DnsResponderLookupNegative.built_unique hb hb']
  obtain ⟨hn, hg, he⟩ := ho
  exact fin_at (shape_answer hn hg (fun x hx => by simp [hg, he] at hx) (fun h => absurd he h))
    (fun h => absurd hn h) ⟨fun x hx => by simp [hg, he] at hx, Or.inl (by simp [hn])⟩

/-! ## `negative` -/

/-- `negative` from a reply with nothing past the answer section: the
authority section holds the zone's SOA RR only. -/
theorem negative_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} (hA : AnIs MI s rp A)
    (z : Usize) (hz : z.val < s.zones_len.val) (rcode : U16)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s rp z rcode = ok (r, s', rp')) :
    True ∧ (r = .Ok () → Fin MI s' rp' A held ∧ True) := by
  refine ⟨trivial, fun hr => ⟨?_, trivial⟩⟩
  have hg := hI.good; have hd := hI.data; obtain ⟨L, hr⟩ := hI.rows
  have hb := hr.built; have hf := hr.allFrom; have ho := hr.isOpen
  have hAL := hA L hb
  obtain ⟨hn0, hg0, he0⟩ := ho
  obtain ⟨hzl, hzr⟩ := DnsResponderStore.zone_view MI hlaw (hg.toW MI none) z hz
  obtain ⟨rs, _hs⟩ := (hg.zoneRowsOk z.val hzl).soa
  have hrs := _hs.row_eq; have hrz := _hs.zone_eq; have hrk := _hs.kind_soa
  have hsoa : ((DnsResponderRun.zoneRows MI s)[z.val]'hzl).soa.val < s.records_len.val := by
    have := (List.getElem?_eq_some_iff.mp hrs).1
    rw [DnsResponderStore.recordRows_length MI (hg.toW MI none)] at this; exact this
  cases (DnsEffect.Responder.Resolve.negative_effect MI s rp z rcode r s' rp').mp h with
  | full soa add => cases hr
  | @added zr row minimum d n s1 s2 reply1 r1 b soa add fits last readRow put =>
    cases soa with
    | mk zone read octets fits' last' readMinimum =>
      rw [hzr, ok.injEq] at zone; subst zone
      have hb' : Built MI s { rp with rcode := rcode } L := hb.withHead rfl rfl rfl rfl rfl rfl
      obtain ⟨hil, y, hA'⟩ := added_at MI hlaw hg { rp with rcode := rcode } L .Authority _ .Own [] hsoa hb'
        ⟨hg0, he0⟩ (fun a l h => by cases h) add
      have hy := hA'.rr; have hb1 := hA'.built
      have hbN : Built MI s1 rp' { L with ns := L.ns ++ [{ y with «name» := y.name }] } := by
        have := hb1; simp only [Secs.add] at this; exact this
      have hb2 := built_ttl MI hlaw hbN hg0 he0 _ last _ readRow put
      have hty : y.type.val = Dns.RRType.soa := by
        obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hy
        have : (recordRows MI s)[((DnsResponderRun.zoneRows MI s)[z.val]'hzl).soa.val]'hil = rs :=
          Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hrs)
        rw [hty, DnsResponderStore.fin16_val, this]; exact hrk
      intro L' hL'
      rw [← DnsResponderLookupNegative.built_unique hb2 hL']
      refine fin_at (shape_soa hg0 he0 (fun x hx => ?_)) (fun _ => hAL)
        ⟨fun x hx => by simp [hg0, he0] at hx, Or.inl (by simp [hn0])⟩
      simp only [hn0, List.nil_append, List.mem_singleton] at hx
      subst hx
      exact hty

/-! ## The address passes -/

/-- The rows of `rp` stand only for RRs with answer section `A`, authority
section `N`, no address of an answer RR's RRSet (`AnSep`), and, for a pass
adding to the other addresses, glue `G`. -/
structure QKAt (part : responder.resolve.Part) (A N G H : List Dns.RR) (L : Secs) : Prop where
  an_sep : AnSep L
  an_eq : L.an = A
  ns_eq : L.ns = N
  gl_eq : part = .Extra → L.gl = G
  extra_mem : ∀ x ∈ L.gl ++ L.ex, x ∈ H

def QK (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (part : responder.resolve.Part) (A N G H : List Dns.RR) : Prop :=
  ∀ L, Built MI s rp L → QKAt part A N G H L

theorem qk_add {L : Secs} {part : responder.resolve.Part} (hpart : 2 ≤ rank part) {y : Dns.RR}
    {A N G H : List Dns.RR}
    (hq : QKAt part A N G H L)
    (hy : ∀ x ∈ L.an, ¬ Dns.SameRRSet x y) (hyH : y ∈ H) :
    QKAt part A N G H (L.add part y) := by
  have h1 := hq.an_sep; have h2 := hq.an_eq; have h3 := hq.ns_eq; have h4 := hq.gl_eq; have h5 := hq.extra_mem
  refine {
    an_sep := anSep_add (by omega) h1 hy, an_eq := ?_, ns_eq := ?_, gl_eq := ?_, extra_mem := ?_ }
  · rw [DnsResponderLookupNegative.add_an L part (by omega) y]; exact h2
  · cases part
    all_goals first | exact h3 | (simp [rank] at hpart)
  · intro he; subst he; exact h4 rfl
  · intro x hx
    have hx' : x ∈ L.gl ++ L.ex ∨ x = y := by
      cases part <;> simp [rank, Secs.add] at hpart hx ⊢ <;> tauto
    rcases hx' with hx' | hx'
    · exact h5 x hx'
    · rw [hx']; exact hyH

theorem addresses_of_walk_q (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (t : Usize) {first stop : Usize} (six : Bool) (cls : U16)
    (part : responder.resolve.Part) (hpart : 2 ≤ rank part) (A N G : List Dns.RR) :
    ∀ ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      Inv MI config held ph s rp → rank ph ≤ rank part →
      QK MI s rp part A N G held →
      DnsEffect.Responder.Resolve.AddressesOf.Walk MI t six cls part first stop s rp i r s' rp' →
      r = .Ok () → QK MI s' rp' part A N G held := by
  intro ph s rp i r s' rp' hI hph hS w
  induction w generalizing ph with
  | done past => exact fun _ => hS
  | pass at_ step rest ih => exact ih ph hI hph hS
  | present at_ answered there inReply step rest ih => exact ih ph hI hph hS
  | @added s s1 s' rp rp1 rp' i i1 d row res at_ answered there add step rest ih =>
    cases at_ with
    | wanted lt read wanted octets view owner =>
      have _hadd := add_inv MI hlaw hI part hph i .Own [] lt (fun a l h => by cases h)
        (addrRow_of_test MI hlaw hI.good part i lt read wanted) add
      have hm1 := _hadd.moves
      obtain ⟨I1, -⟩ := _hadd.on_ok _ rfl
      obtain ⟨L, hR324⟩ := hI.rows; have hb := hR324.built; have ho := hR324.isOpen
      have hS1 : QK MI s1 rp1 part A N G held := by
        intro L' hb'
        obtain ⟨hil, y, hA'⟩ := added_at MI hlaw hI.good rp L part i .Own [] lt hb (open_mono ho hph)
          (fun a l h => by cases h) add
        have hy := hA'.rr; have hbL := hA'.built
        rw [← DnsResponderLookupNegative.built_unique hbL hb']
        obtain ⟨hil', hrec⟩ := DnsResponderStore.record_ok_row MI hlaw s hI.good.sizes.records i lt
        rw [hrec, ok.injEq] at read
        subst read
        obtain ⟨y', hy'⟩ := hI.good.rows _ (List.getElem_mem hil')
        have hyy : y' = y := Option.some.inj (hy'.rr.symm.trans hy)
        subst hyy
        exact qk_add hpart (hS L hb) (not_answered hlaw hb hy' answered)
          (by rw [← hI.data]; exact held_of_row MI s i.val hil hy)
      exact ih part I1 le_rfl hS1
  | full at_ answered there add => exact fun h => by cases h

theorem addresses_of_q (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (t : Usize) (six : Bool) (cls : U16) (glue : Bool) (hph : rank ph ≤ rank (addrPart glue))
    (A N G : List Dns.RR) (hq : QK MI s rp (addrPart glue) A N G held) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    r = .Ok () → QK MI s' rp' (addrPart glue) A N G held :=
  addresses_of_walk_q MI hlaw t six cls _ (by unfold addrPart; split <;> simp [rank]) A N G ph s rp
    _ r s' rp' hI hph hq
    (DnsEffect.Responder.Resolve.addresses_of_walk MI s rp t six cls glue r s' rp' h).choose_spec.choose_spec.choose_spec

/-- `addresses_q`'s walk from row `n`. -/
theorem addresses_walk_q (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {start : Usize} (upto : Usize) (pick : responder.resolve.Pick)
    (A N G : List Dns.RR) :
    ∀ ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (n : Usize) r s' rp',
      Inv MI config held ph s rp → rank ph ≤ rank (pickPart pick) →
      QK MI s rp (pickPart pick) A N G held →
      DnsEffect.Responder.Resolve.Addresses.Walk MI start upto pick s rp n r s' rp' →
      r = .Ok () → QK MI s' rp' (pickPart pick) A N G held := by
  intro ph s rp n r s' rp' hI hph hq w
  induction w generalizing ph with
  | done past => exact fun _ => hq
  | noTarget at_ step rest ih => exact ih ph hI hph hq
  | notTaken at_ notTaken step rest ih => exact ih ph hI hph hq
  | taken at_ taken fresh addrs step rest ih =>
    have hgp := addrPart_glueOf pick
    obtain ⟨-, hI1⟩ := addresses_of_inv MI hlaw hI _ _ _ _ (by rw [hgp]; exact hph) addrs
    have hq1 := addresses_of_q MI hlaw hI _ _ _ _ (by rw [hgp]; exact hph) A N G (by rw [hgp]; exact hq) addrs
    have I1 := hI1 rfl
    have Q1 := hq1 rfl
    rw [hgp] at I1 Q1
    exact ih _ I1 le_rfl Q1
  | full at_ taken fresh addrs => exact fun h => by cases h

/-- An `addresses` walk that starts past its stop adds nothing. -/
theorem addresses_walk_past {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {start stop : Usize} {pick : responder.resolve.Pick} {n : Usize}
    {r : core.result.Result Unit responder.resolve.Full}
    (w : DnsEffect.Responder.Resolve.Addresses.Walk MI start stop pick s rp n r s' rp') (h : stop.val ≤ n.val) :
    s' = s ∧ rp' = rp := by
  cases w with
  | done past => exact ⟨rfl, rfl⟩
  | noTarget at_ step rest => cases at_ with | none lt => omega
  | notTaken at_ notTaken step rest => cases at_ with | some lt => omega
  | taken at_ taken fresh addrs step rest => cases at_ with | some lt => omega
  | full at_ taken fresh addrs => cases at_ with | some lt => omega

/-- `additional` from a reply with nothing past the answer section: other
addresses only, none of an answer RR's RRSet, and only when there is an
answer (the pass reads the answer's rows). -/
theorem additional_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} {r s' rp'} (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) :
    True ∧ (r = .Ok () → Fin MI s' rp' A held) := by
  refine ⟨trivial, fun hr => ?_⟩
  have hI0 := hI
  have hg := hI.good; have hd := hI.data; obtain ⟨L, hrows⟩ := hI.rows
  have hb := hrows.built; have hf := hrows.allFrom; have ho := hrows.isOpen
  obtain ⟨hn0, hg0, he0⟩ := ho
  have hlen : L.an.length = rp.answers.val := by
    obtain ⟨_, _, _hba⟩ := hb; exact _hba.answers_len
  rw [DnsEffect.Responder.Resolve.additional_eq] at h
  have w := (DnsEffect.Responder.Resolve.addresses_effect MI s rp _ _ _ r s' rp').mp h
  by_cases h0 : rp.answers.val = 0
  · obtain ⟨rfl, rfl⟩ := addresses_walk_past w (by simp [h0])
    exact fin_answer hI0
  · have hq0 : QK MI s rp (pickPart .All) L.an [] [] held := by
      intro L' hb'
      rw [← DnsResponderLookupNegative.built_unique hb hb']
      exact {
        an_sep := fun x hx => by simp [hg0, he0] at hx,
        an_eq := rfl, ns_eq := hn0, gl_eq := fun _ => hg0,
        extra_mem := fun x hx => by simp [hg0, he0] at hx }
    have hq := addresses_walk_q MI hlaw _ .All L.an [] [] .Answer s rp _ r s' rp' hI0
      (by simp [rank, pickPart]) hq0 w hr
    intro L' hb'
    have _hqk := hq L' hb'
    have h1 := _hqk.an_sep; have h2 := _hqk.an_eq; have h3 := _hqk.ns_eq; have h4 := _hqk.gl_eq; have h5 := _hqk.extra_mem
    exact fin_at (shape_answer h3 (h4 rfl) h1 (fun _ hne => h0 (by rw [← hlen, ← h2, hne]; rfl)))
      (fun hne => absurd h3 hne) ⟨h5, Or.inl (by simp [h3])⟩

/-! ## `referral` -/

/-- The end of `referral` (the glue, then the other addresses) from a reply
with nothing past the authority section: no address of an answer RR's
RRSet. -/
theorem referral_tail_q (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (hph : rank ph ≤ rank .Authority) (fr upto : Usize) {s1 rp1}
    (h1 : responder.resolve.Server.addresses MI s rp fr upto .Glue = ok (.Ok (), s1, rp1)) {r s' rp'}
    (h : responder.resolve.Server.addresses MI s1 rp1 fr upto .NotGlue = ok (r, s', rp')) :
    r = .Ok () → ∀ L, Built MI s' rp' L → AnSep L ∧ ∀ x ∈ L.gl ++ L.ex, x ∈ held := by
  obtain ⟨L0, hR325⟩ := hI.rows; have hb0 := hR325.built; have ho0 := hR325.isOpen
  have ho1 : L0.gl = [] ∧ L0.ex = [] := open_mono ho0 hph
  have hq0 : QK MI s rp (pickPart .Glue) L0.an L0.ns [] held := fun L' hb' => by
    rw [← DnsResponderLookupNegative.built_unique hb0 hb']
    exact {
      an_sep := fun x hx => by simp [ho1.1, ho1.2] at hx,
      an_eq := rfl, ns_eq := rfl, gl_eq := (fun h => by cases h),
      extra_mem := fun x hx => by simp [ho1.1, ho1.2] at hx }
  have hph' : rank ph ≤ rank (pickPart .Glue) := by cases ph <;> simp_all [rank, pickPart]
  obtain ⟨hs1, hI1⟩ := addresses_inv MI hlaw hI fr upto .Glue hph' h1
  have Q1 := addresses_walk_q MI hlaw upto .Glue L0.an L0.ns [] ph s rp fr _ s1 rp1 hI hph' hq0
    ((DnsEffect.Responder.Resolve.addresses_effect MI s rp fr upto .Glue _ s1 rp1).mp h1) rfl
  have I1 := hI1 rfl
  obtain ⟨L1, hR326⟩ := I1.rows; have hb1 := hR326.built
  have hq1' : QK MI s1 rp1 (pickPart .NotGlue) L0.an L0.ns L1.gl held := fun L' hb' => by
    rw [← DnsResponderLookupNegative.built_unique hb1 hb']
    have _hqk := Q1 L1 hb1
    exact {
      an_sep := _hqk.an_sep, an_eq := _hqk.an_eq, ns_eq := _hqk.ns_eq,
      gl_eq := fun _ => rfl, extra_mem := _hqk.extra_mem }
  intro hr L' hb'
  have hq2 := addresses_walk_q MI hlaw upto .NotGlue L0.an L0.ns L1.gl .Glue s1 rp1 fr r s' rp' I1
    (by simp [rank, pickPart]) hq1'
    ((DnsEffect.Responder.Resolve.addresses_effect MI s1 rp1 fr upto .NotGlue r s' rp').mp h) hr L' hb'
  exact ⟨hq2.an_sep, hq2.extra_mem⟩

theorem referral_walk_q (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z owner : Usize) :
    ∀ ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      Inv MI config held ph s rp → rank ph ≤ rank .Authority →
      DnsEffect.Responder.Resolve.Referral.Walk MI z owner s rp i r s' rp' →
      r = .Ok () → ∀ L, Built MI s' rp' L → AnSep L ∧ ∀ x ∈ L.gl ++ L.ex, x ∈ held := by
  intro ph s rp i r s' rp' hI hph w
  induction w generalizing ph with
  | pass cut step rest ih => exact ih ph hI hph
  | added cut add step rest ih =>
    cases cut with
    | ns lt read isNs octets owned =>
      have _hadd := add_inv MI hlaw hI .Authority hph _ .Own [] lt
        (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) add
      obtain ⟨I1, -⟩ := _hadd.on_ok _ rfl
      exact ih .Authority I1 le_rfl
  | full cut add => exact fun h => by cases h
  | glueFull past stop_ glue => exact fun h => by cases h
  | tail past stop_ glue others => exact referral_tail_q MI hlaw hI hph _ _ glue others

/-- `referral` from a reply with nothing past the answer section: the cut's
NS RRs, the addresses of their targets (`referral_ref`), none of an answer
RR's RRSet. -/
theorem referral_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} (hA : AnIs MI s rp A)
    (z cut : Usize) (hcut : cut.val < s.records_len.val) {r s' rp'}
    (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) :
    r = .Ok () → Fin MI s' rp' A held := by
  intro hr
  have hsep : ∀ L, Built MI s' rp' L → AnSep L ∧ ∀ x ∈ L.gl ++ L.ex, x ∈ held := by
    cases (DnsEffect.Responder.Resolve.referral_effect MI s rp z cut r s' rp').mp h with
    | mk read walk =>
      exact referral_walk_q MI hlaw z _ .Answer s _ 0#usize r s' rp'
        (hI.head responder.write.NOERROR rp.aa rp.blocked) (by simp [rank]) walk hr
  have hg := hI.good; have hd := hI.data; obtain ⟨L, hrows⟩ := hI.rows
  have hb := hrows.built; have hf := hrows.allFrom; have ho := hrows.isOpen
  have hAL := hA L hb
  obtain ⟨hn0, hg0, he0⟩ := ho
  have hL : L = ⟨L.an, [], [], []⟩ := by
    rcases L with ⟨a, b, c, d⟩
    simp only at hn0 hg0 he0
    subst hn0 hg0 he0
    rfl
  rw [hL] at hb hf
  have hS : DnsResponderLookupReferral.RState MI config held (recordRows MI s) (octetsOf MI s) s rp
      ⟨L.an, [], [], []⟩ := { good := hg, data := hd, rows := rfl, oct := rfl, built := hb, allFrom := hf }
  obtain ⟨-, -, -, hres⟩ := DnsResponderLookupReferral.referral_ref MI hlaw hS z cut hcut h
  obtain ⟨hc, yc, hyc, hrest⟩ := hres hr
  obtain ⟨N, G, E, hR⟩ := ref_secs hrest
  have hS' := hR.state; have hN := hR.ns; have hG := hR.glue; have hE := hR.extra
  intro L' hb'
  rw [← DnsResponderLookupNegative.built_unique hS'.built hb']
  have href : RefShape ⟨L.an, N, G, E⟩ yc.name := {
    ns := fun x hx => by
      refine ⟨DnsResponderLookupReferral.nsRow_type (hN x hx), ?_⟩
      obtain ⟨j, hj, hn⟩ := ns_at (hN x hx)
      exact hn.owner,
    glue := hG, extra := hE, an_sep := (hsep _ hS'.built).1 }
  refine fin_at (shape_ref href) (fun _ => hAL) ⟨(hsep _ hS'.built).2, Or.inr fun x hx => ?_⟩
  obtain ⟨j, hj, hn⟩ := ns_at (hN x hx)
  have hr := hn.rr
  rw [← hd]; exact held_of_row MI s j hj hr

/-- `cut_of`'s walk returns a record row. -/
theorem cut_of_fold_lt (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize)
    (x : Slice U8) (a origin : Usize) :
    ∀ (i : Usize) (acc : DnsEffect.Responder.Store.CutOf.Acc) r,
      DnsEffect.Responder.Store.CutOf MI s z x a origin i acc r →
      (∀ b, acc.best = some b → b.val < s.records_len.val) →
      ∀ b, r = some b → b.val < s.records_len.val := by
  intro i acc r h
  unfold DnsEffect.Responder.Store.CutOf at h
  induction h with
  | next lt move succ rest ih =>
    intro hb
    refine ih ?_
    cases move with
    | other => exact hb
    | notCut => exact hb
    | lower => exact hb
    | higher => intro b hbe; simp only [Option.some.injEq] at hbe; subst hbe; exact lt
  | done ge => exact id

theorem cut_lt (MI : responder.Memory M Z R B O S X) {s : responder.Server M Z R B O S X} {z : Usize}
    {x : Slice U8} {a cut : Usize} (h : responder.store.Server.cut_of MI s z x a = ok (some cut)) :
    cut.val < s.records_len.val := by
  obtain ⟨zr, -, h⟩ := (DnsEffect.Responder.Store.cut_of_effect MI s z x a _).mp h
  exact cut_of_fold_lt MI s z x a zr.origin _ _ _ h (fun b hb => by cases hb) cut rfl

end DnsResponderLookupTail
