import DnsEngine.Lemmas.Responder.Lookup.Exact.Cell
import DnsEngine.Effect.Codec.Span
import DnsEngine.Lemmas.Responder.Store.SameDataTrue
import DnsEngine.Effect.Responder.Resolve.SameAsRow

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupNegative (AInv negative_ainv additional_ainv)

namespace DnsResponderLookupExact
variable {M Z R B O S X : Type}
variable (MI : responder.Memory M Z R B O S X)

/-! ## `add_once`: a zone row in the answer section once -/

/-- `same_as_row` saying yes: the staged record and the zone row stand for
the same RR (`SameRR`, RFC 2181 5). -/
theorem same_as_row_true (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : StoreGood MI config s) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) {k : Nat}
    {r : fictionet_proto_dns.dns_message.Record} {x : Dns.RR} (hr : RowFlat (st.val.take k) r x)
    {row : responder.RecordRow} {y : Dns.RR}
    (hy : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (h : responder.resolve.Server.same_as_row MI s r row = ok true) : Dns.SameRR x y := by
  have htype := hr.type_eq; have hcls := hr.class_eq
  have hnend := hr.name_end; have hnat := hr.name_at; have hdend := hr.data_end
  have hdat := hr.data_at; have hdle := hr.data_le; have hxv := hr.name_valid; have hfits := hr.rdata_fits
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨sec, st0, _har⟩ := hg.sizes.arenas
  have hsec := _har.sections_ref; have hst0 := _har.stage_ref; have hroom := _har.stage_room; have hmax := _har.stage_max
  rw [hst, ok.injEq] at hst0; subst hst0
  have hlim := hg.sizes.octets
  have hoclen : (octetsOf MI s).length = oc.val.length := by rw [hov, wireOf_length]
  cases (DnsEffect.Responder.Resolve.same_as_row_effect MI s r row true).mp h with
  | @data st' o' i b hck hcc view octets owner len same =>
  rw [hst, ok.injEq] at view; subst view
  rw [hoc, ok.injEq] at octets; subst octets
  obtain ⟨rest1, hrest1⟩ := drop_of_at hnat
  obtain ⟨c, hcb, hcv⟩ := DnsEngineNames.zones_same_name_rfc st oc _ _ x.name y.name _ _ hxv hy.owner.1
    hrest1 (drop_of_nameAt oc hov hy.owner)
  rw [hcb, ok.injEq] at owner
  have hname : Dns.Name.Equiv x.name y.name := hcv.mp owner
  have hiv : i.val = r.data.end.val - r.data.start.val := by
    rw [DnsEffect.Codec.span_len_eq, ok.injEq] at len
    rw [← len, DnsEffect.Codec.spanLen_val]
  obtain ⟨hyt, hyc, -⟩ := rrOf_fields hy.rr
  obtain ⟨hyfits, -⟩ := rowOk_rrFits hy hlim
  obtain ⟨-, -, hfy, -⟩ := hyfits
  rw [hyt, hyc, fin16_val, fin16_val] at hfy
  have hfx : Dns.Wire.RData.Fits (Dns.rdataFormat row.kind.val row.class.val) x.rdata := by
    rw [← hck, ← hcc, ← htype, ← hcls]; exact hfits
  have hylen : row.data_len.val = (Dns.flatRData y.rdata).length := by
    have := congrArg List.length hy.flat
    have hd := hy.data
    simp only [Dns.slice, List.length_take, List.length_drop] at this
    omega
  have hPl : (st.val.take k).length ≤ st.length := by simp [Slice.length]
  have hax : Dns.Wire.At (wireOf st.val) r.data.start.val (Dns.flatRData x.rdata) :=
    at_prefix (List.take_prefix _ _) hdat
  have hay : Dns.Wire.At (wireOf oc.val) row.data.val (Dns.flatRData y.rdata) := by
    rw [← hov]; exact at_of_slice hy.flat
  have hdata := same_data_true row.kind row.class.val st oc r.data.start i row.data row.data_len
    x.rdata y.rdata hfx hfy hax (by rw [hiv, hdend]; omega) hay hylen
    (by
      rw [hiv]
      have h1 := hdle
      have h2 : (st.val.take k).length ≤ st.val.length := by simp
      have h3 : st.length = st.val.length := rfl
      omega)
    (by have := hy.data; omega) same
  have htv : x.type.val = row.kind.val := by rw [htype, hck]
  exact sameRR_of_data hname (Fin.ext (by rw [hyc, fin16_val, hcls, hcc]))
    (Fin.ext (by rw [hyt, fin16_val, htv])) (by rw [htv]; exact hdata)

theorem forall₂_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
      ∀ n (h1 : n < l1.length) (h2 : n < l2.length), R (l1[n]'h1) (l2[n]'h2)
  | _, _, .nil, n, h1, _ => absurd h1 (by simp)
  | _, _, .cons hab _, 0, _, _ => hab
  | _, _, .cons _ hl, n + 1, h1, h2 => forall₂_getElem hl n (by simpa using h1) (by simpa using h2)

/-- The walk of `add_once` over the answer's rows for zone row `d`, read as
`row`, with the answer section's RRs: the row's RR `y` is there already (a
SameRR copy) and nothing changes, or it goes at the end. -/
theorem add_once_walk_ainv (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) {d : Usize} (hd : d.val < s.records_len.val)
    (hil : d.val < (recordRows MI s).length) {y : Dns.RR}
    (hrow : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) ((recordRows MI s)[d.val]'hil) y)
    {n : Usize} {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.AddOnce.Walk MI s rp d ((recordRows MI s)[d.val]'hil) n r s' rp') :
    r = .Ok () → ∃ (hil : d.val < (recordRows MI s).length) (y : Dns.RR),
      rrOf (octetsOf MI s) ((recordRows MI s)[d.val]'hil) = some y ∧
      ((AInv MI config held .Answer A s' rp' ∧ ∃ x ∈ A, Dns.SameRR x y) ∨
        AInv MI config held .Answer (A ++ [y]) s' rp') := by
  induction w with
  | @present n r0 lt read same =>
    intro _
    obtain ⟨L, hR106⟩ := hI.rows; have hb := hR106.built
    obtain ⟨st, rows, hba⟩ := hb
    have hnr : n.val < rows.length := by have := hba.sections_fit; have := optN_le rp; omega
    rw [row_spec MI s rows hba.sections_ref n hnr, ok.injEq] at read
    subst read
    have hsl : n.val < (rows.val.slice 0 rp.answers.val).length := by
      rw [List.slice_length]; simp [Slice.length] at hnr ⊢; omega
    have hal : n.val < L.an.length := by rw [hba.answers_len]; exact lt
    have hrf := forall₂_getElem hba.answers_flat n.val hsl hal
    have e : (rows.val.slice 0 rp.answers.val)[n.val]'hsl =
        rows.val[n.val]'(by simpa [Slice.length] using hnr) := by
      simp [List.slice]
    rw [e] at hrf
    have hsame := same_as_row_true MI hlaw hI.good hba.stage_ref hrf hrow same
    refine ⟨hil, y, hrow.rr, Or.inl ⟨hI, L.an[n.val]'hal, ?_, hsame⟩⟩
    rw [← hR106.an]; exact List.getElem_mem hal
  | next lt read same step rest ih => exact ih
  | added past add =>
    intro _
    obtain ⟨-, -, hadd⟩ := add_answer_ainv MI hlaw hI d hd add
    obtain ⟨hil', y', hy', hin⟩ := hadd _ rfl
    exact ⟨hil', y', hy', Or.inr hin.1⟩
  | full past add => intro hr; cases hr

/-- `add_once` of zone row `d`, with the answer section's RRs: the row's RR
`y` is already there (a SameRR copy, RFC 2181 5: "servers should suppress
such duplicates") and nothing changes, or it goes at the end. -/
theorem add_once_ainv (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (d : Usize) (hd : d.val < s.records_len.val) {r s' rp'}
    (h : responder.resolve.Server.add_once MI s rp d = ok (r, s', rp')) :
    SameHead rp rp' ∧ Moves MI rp.staged.val s rp s' rp' ∧
    (r = .Ok () → ∃ (hil : d.val < (recordRows MI s).length) (y : Dns.RR),
      rrOf (octetsOf MI s) ((recordRows MI s)[d.val]'hil) = some y ∧
      ((AInv MI config held .Answer A s' rp' ∧ ∃ x ∈ A, Dns.SameRR x y) ∨
        AInv MI config held .Answer (A ++ [y]) s' rp')) := by
  have hmv := add_once_moves MI hlaw rp.staged.val _ s rp d le_rfl (stageLen_of MI hlaw s).choose_spec h
  refine ⟨(DnsResponderLookupBuilt.add_once_inv MI hlaw hI.toInv d hd h).1, hmv, ?_⟩
  obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hI.good.toW MI none) d hd
  cases (DnsEffect.Responder.Resolve.add_once_effect MI s rp d r s' rp').mp h with
  | mk read walk =>
  rw [hrec, ok.injEq] at read
  subst read
  exact add_once_walk_ainv MI hlaw hI hd hil hrow walk

/-- What `node`'s walk over the zone rows ends with, from the reply `rp0`
it started on: the answer section `A0` gained the RRs `Bs` (each a row of
zone `z` owned by `m` that the QTYPE selects), every such row has a copy in
it, AA and the blocked flag kept, RCODE kept or NOERROR (NODATA). -/
structure NodeSel (config : responder.Config) (held A0 Bs : List Dns.RR) (ph : responder.resolve.Part)
    (rows : List responder.RecordRow) (o : Dns.Bytes) (z : Usize) (qtype : U16) (m : Dns.Name)
    (rp0 : responder.write.Reply) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) :
    Prop where
  inv : AInv MI config held ph (A0 ++ Bs) s' rp'
  sel : ∀ x ∈ Bs, SelRR rows o z qtype m x
  selIn : SelIn rows o z qtype m (A0 ++ Bs)
  aa : rp'.aa = rp0.aa
  blocked : rp'.blocked = rp0.blocked
  rcode : rp'.rcode = rp0.rcode ∨ rp'.rcode = responder.write.NOERROR

/-- Zone row `i`, read as `row`, that `node`'s walk passes by: no RR of it
is one the QTYPE selects at `m` in zone `z`, so the rows that are have
copies in `A` past it as before it. -/
theorem selIn_pass (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hg : StoreGood MI config s)
    {z at_ : Usize} {qtype : U16} {m : Dns.Name} (hmv : m.Valid) (hm : StagedName MI s rp at_ m)
    {i i1 : Usize} {row : responder.RecordRow} {A : List Dns.RR}
    (cell : DnsEffect.Responder.Resolve.Node.At MI s z at_ qtype i row false) (step : i1.val = i.val + 1)
    (hS : SelIn ((recordRows MI s).take i.val) (octetsOf MI s) z qtype m A) :
    SelIn ((recordRows MI s).take i1.val) (octetsOf MI s) z qtype m A := by
  obtain ⟨hil, y, hc⟩ := node_cell MI hlaw hg hmv hm cell
  obtain rfl := hc.is_row
  have htk : (recordRows MI s).take (i.val + 1) =
      (recordRows MI s).take i.val ++ [(recordRows MI s)[i.val]'hil] := List.take_succ_eq_append_getElem hil
  have hnot : ∀ y', rrOf (octetsOf MI s) ((recordRows MI s)[i.val]'hil) = some y' →
      ((recordRows MI s)[i.val]'hil).zone = z →
      Dns.QuestionSelectsType qtype.val ((recordRows MI s)[i.val]'hil).kind.val → ¬ Dns.Name.Equiv y'.name m := by
    intro y' hy' hz' hs' he'
    rw [hc.row_ok.rr, Option.some.injEq] at hy'; subst hy'
    exact Bool.false_ne_true (hc.taken_iff.mpr ⟨hz', hs', he'⟩)
  rw [step, htk]
  intro r0 hr0 y' hy' hz' hs' he'
  rcases List.mem_append.mp hr0 with hr0 | hr0
  · exact hS r0 hr0 y' hy' hz' hs' he'
  · rw [List.mem_singleton] at hr0; subst hr0
    exact absurd he' (hnot y' hy' hz' hs')

/-- `node`'s walk over the zone rows from row `i`, the reply `rp0` it
started on: every row of zone `z` owned by the name `m` that the QTYPE
selects has a SameRR copy in the answer section after it, and the answer
section gains such rows only (`NodeSel`). -/
theorem node_walk_ainv (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} {z at_ : Usize} {qtype : U16} {m : Dns.Name} (hmv : m.Valid) (A0 : List Dns.RR)
    (rows0 : List responder.RecordRow) (o0 : Dns.Bytes) (rp0 : responder.write.Reply) {fresh : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {added : I32} {i : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Node.Walk MI z at_ qtype fresh s rp added i res s' rp') :
    ∀ Bs, AInv MI config held .Answer (A0 ++ Bs) s rp → z.val < s.zones_len.val → StagedName MI s rp at_ m →
      recordRows MI s = rows0 → octetsOf MI s = o0 → SameHead rp0 rp →
      (∀ x ∈ Bs, SelRR rows0 o0 z qtype m x) → SelIn (rows0.take i.val) o0 z qtype m (A0 ++ Bs) →
      ∀ st, res = .Ok st → st = .Done ∧
        ∃ Bs' ph, NodeSel MI config held A0 Bs' ph rows0 o0 z qtype m rp0 s' rp' := by
  induction w with
  | pass cell step rest ih =>
    intro Bs hI hz hm hrows hoct hsh hB hS
    subst hrows hoct
    exact ih Bs hI hz hm rfl rfl hsh hB (selIn_pass MI hlaw hI.good hmv hm cell step hS)
  | @put s s1 s' rp rp1 rp' added added1 i i1 row res cell put count step rest ih =>
    intro Bs hI hz hm hrows hoct hsh hB hS
    subst hrows hoct
    obtain ⟨hil, y, hc⟩ := node_cell MI hlaw hI.good hmv hm cell
    obtain rfl := hc.is_row
    have hi := hc.lt; have hrow := hc.row_ok
    have htk : (recordRows MI s).take (i.val + 1) =
        (recordRows MI s).take i.val ++ [(recordRows MI s)[i.val]'hil] := List.take_succ_eq_append_getElem hil
    -- the row is one the QTYPE selects at `m`
    have hselrow : SelRR (recordRows MI s) (octetsOf MI s) z qtype m y := by
      obtain ⟨hcz, hcs, hcn⟩ := hc.taken_iff.mp rfl
      exact ⟨_, {
        mem := List.getElem_mem hil
        rr := hrow.rr
        zone_eq := hcz
        selects := hcs
        name_equiv := hcn }⟩
    -- the rest of the walk, from the state after the row
    have hnext : ∀ Bs1, Moves MI rp.staged.val s rp s1 rp1 → SameHead rp rp1 →
        AInv MI config held .Answer (A0 ++ Bs1) s1 rp1 →
        (∀ x ∈ Bs1, x ∈ Bs ∨ x = y) → (∃ x ∈ A0 ++ Bs1, Dns.SameRR x y) → (∀ x ∈ A0 ++ Bs, x ∈ A0 ++ Bs1) →
        ∀ st, res = .Ok st → st = .Done ∧
          ∃ Bs' ph, NodeSel MI config held A0 Bs' ph (recordRows MI s) (octetsOf MI s) z qtype m rp0 s' rp' := by
      intro Bs1 hm1 hsh1 I1 hBs1 hcopy hsub
      obtain ⟨erows, eoct, erl, ezl⟩ := keeps_rows MI hm1.keeps
      refine ih Bs1 I1 (by rw [ezl]; exact hz) (StagedName.moves MI hlaw hm hm1) erows eoct
        (SameHead.trans hsh hsh1) ?_ ?_
      · intro x hx
        rcases hBs1 x hx with hx | rfl
        · exact hB x hx
        · exact hselrow
      · rw [step, htk]
        intro r0 hr0 y0 hy0 hz0 hs0 he0
        rcases List.mem_append.mp hr0 with hr0 | hr0
        · obtain ⟨x, hx, hxy⟩ := hS r0 hr0 y0 hy0 hz0 hs0 he0
          exact ⟨x, hsub x hx, hxy⟩
        · rw [List.mem_singleton] at hr0; subst hr0
          rw [hrow.rr, Option.some.injEq] at hy0; subst hy0
          exact hcopy
    have hgain : ∀ x ∈ Bs ++ [y], x ∈ Bs ∨ x = y := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (List.mem_singleton.mp hx)
    cases put with
    | add isFresh add =>
      obtain ⟨hm1, hsh1, hadd1⟩ := add_answer_ainv MI hlaw hI i hi add
      obtain ⟨hil', y', hy', hin⟩ := hadd1 _ rfl
      rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
      exact hnext (Bs ++ [y]) hm1 hsh1 (by rw [← List.append_assoc]; exact hin.1) hgain
        ⟨y, by simp, DnsResponderStore.sameRR_refl _⟩ (fun x hx => by rw [← List.append_assoc]; exact List.mem_append_left _ hx)
    | once notFresh once =>
      obtain ⟨hsh1, hm1, hadd1⟩ := add_once_ainv MI hlaw hI i hi once
      obtain ⟨hil', y', hy', hcase⟩ := hadd1 rfl
      rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
      rcases hcase with ⟨I1, hcopy⟩ | I1
      · exact hnext Bs hm1 hsh1 I1 (fun x hx => Or.inl hx) hcopy (fun x hx => hx)
      · exact hnext (Bs ++ [y]) hm1 hsh1 (by rw [← List.append_assoc]; exact I1) hgain
          ⟨y, by simp, DnsResponderStore.sameRR_refl _⟩ (fun x hx => by rw [← List.append_assoc]; exact List.mem_append_left _ hx)
  | full cell put => intro _ _ _ _ _ _ _ _ _ st hst; cases hst
  | @nodata s s1 rp rp1 i r past neg =>
    intro Bs hI hz hm hrows hoct hsh hB hS st hst
    subst hrows hoct
    cases r with
    | Err u => simp [DnsEffect.Responder.Resolve.doneOr] at hst
    | Ok u =>
    cases u
    have hdone : st = .Done := by
      simp only [DnsEffect.Responder.Resolve.doneOr, core.result.Result.Ok.injEq] at hst; exact hst.symm
    obtain ⟨-, hn1⟩ := negative_ainv MI hlaw hI (by simp [rank]) z hz _ neg
    obtain ⟨I1, hrc, haa, hbl⟩ := hn1 rfl
    have hlen : (recordRows MI s).length ≤ i.val := by
      rw [recordRows_length MI (hI.good.toW MI none)]; exact past
    rw [List.take_of_length_le hlen] at hS
    exact ⟨hdone, Bs, _, {
      inv := I1
      sel := hB
      selIn := hS
      aa := haa.trans hsh.2.1
      blocked := hbl.trans hsh.2.2
      rcode := Or.inr hrc }⟩
  | @answered s s1 rp rp1 added i r past some addl =>
    intro Bs hI hz hm hrows hoct hsh hB hS st hst
    subst hrows hoct
    cases r with
    | Err u => simp [DnsEffect.Responder.Resolve.doneOr] at hst
    | Ok u =>
    cases u
    have hdone : st = .Done := by
      simp only [DnsEffect.Responder.Resolve.doneOr, core.result.Result.Ok.injEq] at hst; exact hst.symm
    obtain ⟨hsh1, hn1⟩ := additional_ainv MI hlaw hI addl
    have hlen : (recordRows MI s).length ≤ i.val := by
      rw [recordRows_length MI (hI.good.toW MI none)]; exact past
    rw [List.take_of_length_le hlen] at hS
    have hsh2 := SameHead.trans hsh hsh1
    exact ⟨hdone, Bs, _, {
      inv := hn1 rfl
      sel := hB
      selIn := hS
      aa := hsh2.2.1
      blocked := hsh2.2.2
      rcode := Or.inl hsh2.1 }⟩

end DnsResponderLookupExact
