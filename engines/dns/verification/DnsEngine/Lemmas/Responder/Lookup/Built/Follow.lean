import DnsEngine.Lemmas.Responder.Lookup.Built.Steps

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish

namespace DnsResponderLookupBuilt
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

/-! ## Names in place: `zones::skip` -/

theorem ok_of_spec' {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem usize_add_ok' (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Std.Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec' (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-- An octet as the spec's. -/
def u8b (b : Std.U8) : UInt8 := UInt8.ofBitVec b.bv

theorem u8b_toNat (b : Std.U8) : (u8b b).toNat = b.val := rfl

theorem name_flat_cons' (l : Dns.Label) (ls : Dns.Name) :
    Dns.Name.flat (l :: ls) = l.length.toUInt8 :: (l ++ Dns.Name.flat ls) := by
  simp [Dns.Name.flat]

theorem skip_loop_spec (x : Slice Std.U8) :
    ∀ (m : Nat) (n : Dns.Name) (here k nlim : Std.Usize) (rest : Dns.Bytes),
      k.val + m = nlim.val →
      m ≤ n.length →
      (∀ l ∈ n, Dns.Label.Valid l) →
      (x.val.drop here.val).map u8b = Dns.Name.flat n ++ rest →
      ∃ pos, zones.skip_loop x nlim here k = ok pos ∧
        (x.val.drop pos.val).map u8b = Dns.Name.flat (n.drop m) ++ rest := by
  intro m
  induction m with
  | zero =>
    intro n here k nlim rest hkm _ _ hx
    have hge : ¬ (k < nlim) := by scalar_tac
    refine ⟨here, ?_, by simpa using hx⟩
    unfold zones.skip_loop; simp [hge]
  | succ m ih =>
    intro n here k nlim rest hkm hle hv hx
    cases n with
    | nil => simp at hle
    | cons l ls =>
      have hl := hv l (List.mem_cons_self ..)
      have hlt_k : k < nlim := by scalar_tac
      have hx' : (x.val.drop here.val).map u8b =
          l.length.toUInt8 :: (l ++ (Dns.Name.flat ls ++ rest)) := by
        rw [hx, name_flat_cons', List.cons_append, List.append_assoc]
      have hstep : here.val + (l.length + 1) ≤ x.val.length := by
        have := congrArg List.length hx'
        simp [List.length_map, List.length_drop] at this; omega
      have hlt_x : here < Slice.len x := by scalar_tac
      have hx_lt : here.val < x.val.length := by scalar_tac
      have hoct : message.octet x here = ok (x.val[here.val]'hx_lt) := by
        unfold message.octet
        simp [hlt_x, Slice.index_usize, List.getElem?_eq_getElem hx_lt]
      have hxtag : (x.val[here.val]'hx_lt).val = l.length := by
        rw [List.drop_eq_getElem_cons hx_lt, List.map_cons] at hx'
        have := congrArg List.head? hx'; simp at this
        have hl' := hl; simp only [Dns.Label.Valid] at hl'
        have hmod : l.length.toUInt8.toNat = l.length := by
          simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l.length < 256)]
        have hval := congrArg UInt8.toNat this
        rwa [u8b_toNat, hmod] at hval
      have htag_cast : (UScalar.cast .Usize (x.val[here.val]'hx_lt)).val = l.length := by
        have : (UScalar.cast .Usize (x.val[here.val]'hx_lt)).val = (x.val[here.val]'hx_lt).val := by scalar_tac
        omega
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok' (UScalar.cast .Usize (x.val[here.val]'hx_lt)) 1#usize (by
        have := hl.2; scalar_tac)
      obtain ⟨here1, hhere1, hhere1v⟩ := usize_add_ok' here i2 (by simp at hi2v; scalar_tac)
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok' k 1#usize (by scalar_tac)
      have hx_next : (x.val.drop here1.val).map u8b = Dns.Name.flat ls ++ rest := by
        have hd := congrArg (List.drop (l.length + 1)) hx'
        rw [← List.map_drop, List.drop_drop] at hd
        simp only [List.drop_succ_cons, List.drop_append_of_le_length (le_refl _),
          List.drop_length, List.nil_append] at hd
        have hsum : here1.val = here.val + (l.length + 1) := by simp at hi2v hhere1v; omega
        rw [hsum, hd]
      obtain ⟨pos, hpos, hpos_drop⟩ := ih ls here1 k1 nlim rest
        (by simp at hk1v; omega) (by simp at hle; omega)
        (fun a ha => hv a (List.mem_cons_of_mem _ ha)) hx_next
      refine ⟨pos, ?_, by simpa using hpos_drop⟩
      unfold zones.skip_loop
      simp [hlt_k, hoct, lift, bind_ok, hi2, hhere1, hk1, hpos]

/-- `zones::skip`: past the first `k` labels of a name in place. -/
theorem skip_spec (x : Slice Std.U8) (a k : Std.Usize) (n : Dns.Name) (rest : Dns.Bytes)
    (hk : k.val ≤ n.length) (hv : ∀ l ∈ n, Dns.Label.Valid l)
    (hx : (x.val.drop a.val).map u8b = Dns.Name.flat n ++ rest) :
    ∃ pos, zones.skip x a k = ok pos ∧ (x.val.drop pos.val).map u8b = Dns.Name.flat (n.drop k.val) ++ rest := by
  obtain ⟨pos, h, hd⟩ := skip_loop_spec x k.val n a 0#usize k rest (by simp) hk hv hx
  exact ⟨pos, by unfold zones.skip; exact h, hd⟩

theorem rdataFormat_dname (c : Nat) : Dns.rdataFormat 39 c = .dname := by
  unfold Dns.rdataFormat
  simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa,
    Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr,
    Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]

/-- A held DNAME's RDATA is one valid name, its target (RFC 6672 2.1). -/
theorem dname_target {o : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow} {row : responder.RecordRow}
    {y : Dns.RR} (hrow : DnsResponderStore.RowOk o lim zs row y) (hlim : lim ≤ o.length)
    (hk : row.kind = responder.store.DNAME) :
    ∃ t : Dns.Name, y.rdata = .fields [] [t] [] ∧ t.Valid ∧ y.type.val = 39 := by
  obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hrow.rr
  have h39 : y.type.val = 39 := by rw [hty, DnsResponderStore.fin16_val, hk]; exact DnsResponderStore.DNAME_val
  have hfits := (DnsResponderStore.rowOk_rrFits hrow hlim).1.2.2.1
  rw [h39, rdataFormat_dname] at hfits
  cases hr : y.rdata
  case fields f ns tl =>
    rw [hr] at hfits
    obtain ⟨hv, hl, ht⟩ := hfits
    simp only [Dns.Wire.ExtLayout] at hl
    obtain ⟨rfl, hl1⟩ := hl
    simp only [Dns.Wire.ExtTail] at ht
    subst ht
    match ns, hl1, hv with
    | [t], _, hv => exact ⟨t, rfl, hv t (List.mem_singleton_self _), h39⟩
  all_goals (rw [hr] at hfits; simp only [Dns.Wire.RData.Fits] at hfits)

/-! ## `stage_again`'s copy -/

theorem stage_again_loop_content (fr len at_ : Usize) (out0 : Slice U8) (hfr : fr.val + len.val ≤ at_.val)
    (ho : at_.val + len.val ≤ out0.length) :
    ∀ (k : Nat) (i : Usize) (out : Slice U8), len.val - i.val = k → i.val ≤ len.val →
      out.val = DnsResponderEcho.copied out0.val out0.val fr.val at_.val i.val →
      ∃ out', responder.write.Server.stage_again_loop fr len at_ out i = ok out' ∧
        out'.val = DnsResponderEcho.copied out0.val out0.val fr.val at_.val len.val := by
  have hmax := slice_len_le out0
  intro k
  induction k with
  | zero =>
    intro i out hk hi hout
    have hil : i.val = len.val := by omega
    have hlt : ¬ i < len := by scalar_tac
    refine ⟨out, ?_, by rw [hout, hil]⟩
    rw [responder.write.Server.stage_again_loop]
    simp [hlt]
  | succ k ih =>
    intro i out hk hi hout
    have hlt : i < len := by scalar_tac
    have hlen : out.val.length = out0.val.length := by
      rw [hout]; exact DnsResponderEcho.copied_length _ _ _ _ _ (by simp [Slice.length] at ho; omega)
        (by simp [Slice.length] at ho; omega)
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok' fr i (by scalar_tac)
    have hxi : i1.val < out.val.length := by rw [hlen]; simp [Slice.length] at ho; omega
    obtain ⟨b, hb, hbv⟩ := ok_of_spec' (Slice.index_usize_spec out i1 (by simp [Slice.length]; omega))
    obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok' at_ i (by scalar_tac)
    obtain ⟨sl, hs, hsv⟩ := ok_of_spec' (Slice.update_spec out i3 b (by
      simp [Slice.length] at ho ⊢; omega))
    obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok' i 1#usize (by scalar_tac)
    have hb' : b = out0.val[fr.val + i.val]'(by simp [Slice.length] at ho; omega) := by
      rw [hbv]
      have hol : fr.val + i.val < out0.val.length := by simp [Slice.length] at ho; omega
      rw [List.getElem_of_eq hout, DnsResponderEcho.copied_getElem _ _ _ _ _ (by simp [Slice.length] at ho; omega)
        (by simp [Slice.length] at ho; omega)]
      have hc : ¬ (at_.val ≤ i1.val ∧ i1.val < at_.val + i.val) := by omega
      simp only [hc, ↓reduceDIte]
      congr 1
    have hsv' : sl.val = DnsResponderEcho.copied out0.val out0.val fr.val at_.val i4.val := by
      rw [hsv, Slice.set_val_eq, hout, hb', hi3v, hi4v]
      exact DnsResponderEcho.copied_set out0.val out0.val fr.val at_.val i.val (by
        simp [Slice.length] at ho; omega) (by simp [Slice.length] at ho; omega)
    obtain ⟨out', hl, hv⟩ := ih i4 sl (by simp at hi4v; omega) (by simp at hi4v; omega) hsv'
    refine ⟨out', ?_, hv⟩
    rw [responder.write.Server.stage_again_loop]
    simp only [hlt, ↓reduceIte, hi1, bind_ok, hb, hi3, hs, hi4]
    exact hl

/-- `stage_again` copies `len` staged octets from `fr` to the end of the
staged octets, when they fit. -/
structure StageAgainPrefixAt (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (fr len : Usize)
    (st : Slice U8) (a : Usize) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply)
    (t : S) (st' : Slice U8) (i : Usize) : Prop where
  server_eq : s' = { s with arenas := { s.arenas with stage := t } }
  stage_ref : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st'
  len_eq : st'.length = st.length
  at_eq : a = rp.staged
  reply_eq : rp' = { rp with staged := i }
  staged_val : i.val = rp.staged.val + len.val
  src_le : fr.val + len.val ≤ rp.staged.val
  dst_le : i.val ≤ st.length
  prefix_eq : st'.val.take i.val = st.val.take rp.staged.val ++ (st.val.drop fr.val).take len.val

theorem stage_again_prefix (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (fr len : Usize)
    (st : Slice U8) (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    {a : Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage_again MI s rp fr len = ok (some a, s', rp')) :
    ∃ (t : S) (st' : Slice U8) (i : Usize), StageAgainPrefixAt MI s rp fr len st a s' rp' t st' i := by
  obtain ⟨out, back, hm, _hr6⟩ := hlaw.stage s.arenas.stage; obtain ⟨hr, hback⟩ := _hr6
  rw [hst, ok.injEq] at hr; subst hr
  unfold responder.write.Server.stage_again at h
  obtain ⟨⟨a1, a2⟩, hm1, h⟩ := bind_eq_ok h
  rw [hm, ok.injEq, Prod.mk.injEq] at hm1
  obtain ⟨rfl, rfl⟩ := hm1
  simp only [uncurry_apply_pair] at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  have hiv := DnsResponderStore.sub_val hi
  have hi3v := DnsResponderStore.sub_val hi3
  split at h
  · simp at h
  · rename_i hg
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hg
    obtain ⟨⟨⟨hg1, hg2⟩, hg3⟩, hg4⟩ := hg
    have h1 : fr.val ≤ rp.staged.val := by scalar_tac
    have h2 : len.val ≤ i.val := by scalar_tac
    have h3 : rp.staged.val ≤ st.length := by have := (UScalar.le_equiv _ _).mp hg3; simpa [Slice.len_val] using this
    have h4 : len.val ≤ i3.val := by scalar_tac
    simp only [Slice.len_val] at hi3v
    obtain ⟨out1, hl, h⟩ := bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    have hi4v := DnsResponderStore.add_val hi4
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨ha, rfl, rfl⟩ := h
    simp only [Option.some.injEq] at ha
    obtain ⟨out', hl', hv'⟩ := stage_again_loop_content fr len rp.staged st (by omega) (by omega) len.val 0#usize st
      (by simp) (by simp) (by simp [DnsResponderEcho.copied])
    rw [hl, ok.injEq] at hl'; subst hl'
    have hl1 : out1.length = st.length := by
      simp only [Slice.length]; rw [hv']
      exact DnsResponderEcho.copied_length _ _ _ _ _ (by simp [Slice.length] at *; omega)
        (by simp [Slice.length] at *; omega)
    refine ⟨back out1, out1, i4, {
      server_eq := rfl, stage_ref := hback out1 hl1, len_eq := hl1, at_eq := ha.symm,
      reply_eq := rfl, staged_val := hi4v, src_le := by omega, dst_le := by omega, prefix_eq := ?_ }⟩
    rw [hv', hi4v]
    unfold DnsResponderEcho.copied
    have hst1 : (st.val.take rp.staged.val).length = rp.staged.val := by
      simp only [List.length_take, Slice.length] at h3 ⊢; omega
    have hst2 : ((st.val.drop fr.val).take len.val).length = len.val := by
      simp only [List.length_take, List.length_drop, Slice.length] at h3 ⊢; omega
    have hlen12 : rp.staged.val + len.val ≤ (st.val.take rp.staged.val ++ (st.val.drop fr.val).take len.val).length := by
      rw [List.length_append, hst1, hst2]
    rw [List.take_append_of_le_length hlen12]
    exact List.take_of_length_le (by rw [List.length_append, hst1, hst2])

/-! ## Names spliced -/

/-- The labels of a name, each with its length octet, without the root. -/
def encs (n : Dns.Name) : Dns.Bytes := (n.map (fun l => l.length.toUInt8 :: l)).flatten

theorem flat_eq (n : Dns.Name) : n.flat = encs n ++ [0] := rfl

theorem flat_append (a b : Dns.Name) : (a ++ b).flat = encs a ++ b.flat := by
  simp [flat_eq, encs, List.map_append, List.flatten_append, List.append_assoc]

theorem flat_split (n : Dns.Name) (k : Nat) : n.flat = encs (n.take k) ++ Dns.Name.flat (n.drop k) := by
  conv_lhs => rw [← List.take_append_drop k n]
  exact flat_append _ _

theorem valid_append {a b : Dns.Name} (ha : ∀ l ∈ a, Dns.Label.Valid l) (hb : ∀ l ∈ b, Dns.Label.Valid l)
    (hw : (a ++ b).flat.length ≤ 255) : (a ++ b).Valid := by
  refine ⟨fun l hl => ?_, by rw [← Dns.Wire.length_flat]; exact hw⟩
  rcases List.mem_append.mp hl with h | h
  · exact ha l h
  · exact hb l h

theorem map_drop_u8 (x : List Std.U8) (a : Nat) :
    (x.drop a).map u8b = (wireOf x).drop a := by simp [wireOf, List.map_drop]; rfl

/-! ## DNAME -/

/-- `dname` for the DNAME row `d` and the name at `at_`: the DNAME, then a
CNAME from the name to the name the DNAME's target makes of it. Completion
keeps the answer-only invariant, including on substitution overflow. -/
theorem dname_answer_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (d at_ len : Usize) (hd : d.val < s.records_len.val)
    (hdk : ∀ hj : d.val < (recordRows MI s).length, ((recordRows MI s)[d.val]'hj).kind = responder.store.DNAME)
    (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.dname MI s rp d at_ len = ok (r, s', rp')) :
    (r = .Ok .Done → Inv MI config held .Answer s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → Inv MI config held .Answer s' rp' ∧ NameIn MI s' rp' a l) := by
  obtain ⟨hil, y, hrec, hrow⟩ := DnsResponderStore.row_view MI hlaw (hI.good.toW MI none) d hd
  obtain ⟨t, hyt, htv, hy39⟩ := dname_target hrow hI.good.sizes.octets (hdk hil)
  have hyh := held_of_row MI s _ hil hrow.rr
  rw [hI.data] at hyh
  unfold responder.resolve.Server.dname at h
  obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨-, hadd1⟩ := add_once_inv MI hlaw hI d hd h1
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hm1 := add_once_moves MI hlaw rp.staged.val Ls s rp d le_rfl hLs h1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  swap
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨_, rfl⟩ := from_residual_err hr2
    constructor
    · intro impossible
      cases impossible
    · intro _ _ impossible
      cases impossible
  have I1 := hadd1 (branch_cont hcf)
  have hn1 := hn.moves hm1 hlaw
  obtain ⟨row, hrow1, h⟩ := bind_eq_ok h
  rw [hm1.keeps.record, hrec, ok.injEq] at hrow1; subst hrow1
  obtain ⟨st1, hst1, h⟩ := bind_eq_ok h
  obtain ⟨oc, hoc, h⟩ := bind_eq_ok h
  obtain ⟨above, -, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨pre, hpre, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  have hi3v := DnsResponderStore.add_val hi3
  -- the name at `at_`, its labels and the octets of its first `i1` labels
  obtain ⟨n0, hn0v, hn0l, hn0at⟩ := hn1
  obtain ⟨rest, hrest⟩ := drop_of_at (hn0at st1 hst1)
  obtain ⟨iv, hiv, hivv⟩ := DnsEngineNames.zones_labels_rfc st1 at_ n0 rest hn0v hrest
  rw [hi, ok.injEq] at hiv; subst hiv
  have hi1v := DnsResponderStore.sub_val hi1
  obtain ⟨pos, hpos, hposd⟩ := skip_spec st1 at_ i1 n0 rest (by omega) hn0v.1 hrest
  rw [hi2, ok.injEq] at hpos; subst hpos
  have hprev := DnsResponderStore.sub_val hpre
  have hflat := flat_split n0 i1.val
  have hfl0 : 0 < (Dns.Name.flat (n0.drop i1.val)).length := by simp [flat_eq]
  have hpre_len : pre.val = (encs (n0.take i1.val)).length := by
    have e1 := congrArg List.length hrest
    have e2 := congrArg List.length hposd
    rw [hflat] at e1
    simp only [List.length_map, List.length_drop, List.length_append] at e1 e2
    omega
  have hA : wireOf ((st1.val.drop at_.val).take pre.val) = encs (n0.take i1.val) := by
    have : wireOf ((st1.val.drop at_.val).take pre.val) =
        ((st1.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv)).take pre.val := by
      simp [wireOf, List.map_take]
    rw [this, hrest, hflat, List.append_assoc, hpre_len, List.take_left]
  have hov : octetsOf MI s = wireOf oc.val := by
    obtain ⟨oc', hoc', hov⟩ := DnsResponderStore.octets_ok MI hlaw s
    have hoc1 : responder.store.Server.octets MI s1 = responder.store.Server.octets MI s := by
      obtain ⟨t1, t2, he, _hr5⟩ := hm1.keeps; obtain ⟨-, -⟩ := _hr5; rw [he]; rfl
    rw [hoc1, hoc', ok.injEq] at hoc; rw [hov, hoc]
  have hB : wireOf ((oc.val.drop ((recordRows MI s)[d.val]'hil).data.val).take
      ((recordRows MI s)[d.val]'hil).data_len.val) = t.flat := by
    rw [wireOf_seg, ← hov, hrow.flat, hyt]
    simp [Dns.flatRData]
  have htl : t.flat.length = ((recordRows MI s)[d.val]'hil).data_len.val := by
    rw [← hB, wireOf_length, List.length_take, List.length_drop]
    have := hrow.data; have := hI.good.sizes.octets
    have : (octetsOf MI s).length = oc.val.length := by rw [hov, wireOf_length]
    omega
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun _ => I1.head _ _ _, fun _ _ impossible => by cases impossible⟩
  rename_i hg3
  have hi3le : i3.val ≤ 255 := by
    simp only [responder.names.NAME_MAX, gt_iff_lt, not_lt] at hg3; scalar_tac
  obtain ⟨Ls1, hLs1⟩ := stageLen_of MI hlaw s1
  obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    constructor
    · intro impossible
      cases impossible
    · intro _ _ impossible
      cases impossible
  rename_i nm
  obtain ⟨t2, st2, i', _hsap⟩ :=
    stage_again_prefix MI hlaw s1 rp1 at_ pre st1 hst1 h2
  have hs2 := _hsap.server_eq; have hst2 := _hsap.stage_ref; have hl2 := _hsap.len_eq; have hnm := _hsap.at_eq
  have hrp2 := _hsap.reply_eq; have hi'v := _hsap.staged_val; have hfit2 := _hsap.src_le; have hi'le := _hsap.dst_le
  have hP2 := _hsap.prefix_eq
  obtain ⟨hm2, -, -⟩ := stage_again_moves MI hlaw s1 rp1 at_ pre rp1.staged.val le_rfl Ls1 hLs1 h2
  have I2 := inv_staged hlaw I1 (stage_again_shape MI hlaw s1 rp1 at_ pre h2) hm2
    (fun a ha st h' => by rw [hst1, ok.injEq] at h'; subst h'; rw [hrp2]; exact hi'le)
  subst hs2 hrp2 hnm
  obtain ⟨⟨o3, s3, rp3⟩, h3, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  have hoc2 : MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref
      ({ s1 with arenas := { s1.arenas with stage := t2 } } : responder.Server M Z R B O S X).arenas.octets =
      ok oc := hoc
  obtain ⟨t3, st3, hs3, _hr4⟩ := stage_octets_prefix MI hlaw _ _ _ _ st2 hst2
    (by rw [hl2]; exact hi'le) oc hoc2 h3
  obtain ⟨hst3, hl3, hc3⟩ := _hr4
  have hm3 := (stage_octets_moves MI hlaw _ { rp1 with staged := i' } _ _ i'.val le_rfl _
    (hm2.keeps.stageLen hLs1 hlaw) h3).1
  rcases hc3 with ⟨ho3, hrp3, -⟩ | ⟨ho3, hfit3, hroom3, ⟨i'', hi''v, hrp3, hP3⟩⟩
  · subst ho3
    simp [core.option.Option.is_none] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    constructor
    · intro impossible
      cases impossible
    · intro _ _ impossible
      cases impossible
  subst ho3
  simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at h
  have I3 := inv_restage hlaw I2 t3 i'' (by rw [← hrp3]; exact hs3 ▸ hm3) (fun st h' => by
    rw [hst2, ok.injEq] at h'; subst h'; rw [hi''v]; exact hroom3)
  subst hs3 hrp3
  obtain ⟨e4, he4, h⟩ := bind_eq_ok h
  obtain ⟨e5, he5, h⟩ := bind_eq_ok h
  obtain ⟨e6, he6, h⟩ := bind_eq_ok h
  obtain ⟨⟨r4, s4, rp4⟩, h4, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  have he4v := DnsResponderStore.add_val he4
  have he5v := DnsResponderStore.add_val he5
  have he6v := DnsResponderStore.add_val he6
  -- the staged octets
  obtain ⟨L1, ⟨st1', rows1, _hba⟩, -⟩ := I1.rows
  have hst1' := _hba.stage_ref; have hstg1 := _hba.staged_le
  rw [hst1, ok.injEq] at hst1'; subst hst1'
  have hP1l : (st1.val.take rp1.staged.val).length = rp1.staged.val := by
    simp only [List.length_take, Slice.length] at hstg1 ⊢; omega
  set SA := (st1.val.drop at_.val).take pre.val with hAdef
  set SB := (oc.val.drop ((recordRows MI s)[d.val]'hil).data.val).take
    ((recordRows MI s)[d.val]'hil).data_len.val with hBdef
  have hP : st3.val.take i''.val = st1.val.take rp1.staged.val ++ (SA ++ SB) := by
    rw [hP3, hP2, List.append_assoc]
  set m' : Dns.Name := n0.take i1.val ++ t with hm'
  have hm'flat : m'.flat = wireOf (SA ++ SB) := by
    rw [hm', flat_append, wireOf_append, hA, hB]
  have hm'len : m'.flat.length = i3.val := by
    rw [hm'flat, wireOf_length, List.length_append, hAdef, hBdef, ← wireOf_length, hA, ← wireOf_length (List.take _ _), hB,
      htl, ← hpre_len, hi3v]
  have hm'v : m'.Valid := by
    refine valid_append (fun l hl => hn0v.1 l (List.mem_of_mem_take hl)) htv.1 (by rw [← hm', hm'len]; exact hi3le)
  have hatm : Dns.Wire.At (wireOf (st3.val.take i''.val)) rp1.staged.val m'.flat := by
    rw [hP, hm'flat]
    have := at_mid (st1.val.take rp1.staged.val) (SA ++ SB) []
    rwa [List.append_nil, hP1l] at this
  have hp13 : st1.val.take rp1.staged.val <+: st3.val.take i''.val := by rw [hP]; exact List.prefix_append _ _
  have hi''v' : i''.val = rp1.staged.val + i3.val := by simp only at hi''v; rw [hi''v, hi'v, hi3v]; omega
  let x : Dns.RR := {
    «name» := n0,
    type := fin16 responder.store.CNAME,
    rclass := fin16 ((recordRows MI s)[d.val]'hil).«class»,
    ttlRaw := fin32 ((recordRows MI s)[d.val]'hil).ttl,
    rdata := .cname m' }
  have hx : ∀ st : Slice U8, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t3 = ok st →
      RowFlat (st.val.take i''.val)
        { responder.write.EMPTY with
          «name».wire.start := at_, «name».wire.«end» := e4, kind := responder.store.CNAME,
          «class» := ((recordRows MI s)[d.val]'hil).«class»,
          ttl := ((recordRows MI s)[d.val]'hil).ttl, data.start := rp1.staged, data.«end» := e6 } x := by
    intro st h'
    rw [hst3, ok.injEq] at h'; subst h'
    exact {
      not_opt := by rw [DnsResponderStore.CNAME_val]; decide
      type_eq := rfl
      class_eq := rfl
      ttl_eq := rfl
      name_end := by show e4.val = at_.val + n0.flat.length; rw [he4v, hn0l]
      name_at := by show Dns.Wire.At _ at_.val n0.flat; exact at_prefix hp13 (hn0at st1 hst1)
      data_end := by
        show e6.val = rp1.staged.val + (Dns.flatRData (.cname m')).length
        show e6.val = rp1.staged.val + m'.flat.length
        rw [he6v, he5v, hm'len, hi3v]; omega
      data_at := by show Dns.Wire.At _ rp1.staged.val (Dns.flatRData (.cname m')); exact hatm
      data_le := by
        show e6.val ≤ (st3.val.take i''.val).length
        rw [hP, List.length_append, hP1l, ← wireOf_length (SA ++ SB), ← hm'flat, hm'len, he6v, he5v, hi3v]; omega
      name_valid := hn0v
      rdata_fits := by
        show Dns.Wire.RData.Fits (Dns.rdataFormat (fin16 responder.store.CNAME).val _) (.cname m')
        rw [DnsResponderStore.fin16_val, DnsResponderStore.CNAME_val, rdataFormat_cname]; exact hm'v
    }
  have g3 := I3.good
  have d3 := I3.data
  have _hs3 := I3; obtain ⟨L3, hb3, hf3, ho3⟩ := _hs3.rows
  have _hpb := push_built MI hlaw _ _ L3 .Answer _ x hb3 ho3 hx h4
  have e1 := _hpb.staged; have hpush := _hpb.built_ok
  have hm4 := push_moves MI hlaw _ _ .Answer _ 0 (Nat.zero_le _) h4
  obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
  split at h
  swap
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨_, rfl⟩ := from_residual_err hr2
    constructor
    · intro impossible
      cases impossible
    · intro _ _ impossible
      cases impossible
  obtain ⟨g4, d4⟩ := keeps_good MI hm4.keeps g3
  have hfx : FromZones held x := by
    obtain ⟨-, hcl, htt⟩ := DnsResponderStore.rrOf_fields hrow.rr
    refine Or.inr (Or.inr ⟨y, hyh, hy39, ⟨?_, ?_, ?_, ⟨m', rfl, hm'v⟩⟩⟩)
    · show (fin16 responder.store.CNAME).val = 5
      rw [DnsResponderStore.fin16_val, DnsResponderStore.CNAME_val]
    · show fin16 _ = y.rclass; rw [hcl]
    · show fin32 _ = y.ttlRaw; rw [htt]
  have hs4 : s4.arenas.stage = t3 := by
    obtain ⟨_, rows3, _hba3⟩ := hb3
    have hrows3 := _hba3.sections_ref
    obtain ⟨t4, rfl, -⟩ := push_spec MI hlaw _ _ .Answer _ rows3 hrows3 h4
    rfl
  have answerInv : Inv MI config held .Answer s4 rp4 :=
    Inv.frame I3 (.server .stage :: .server .sections :: RespInvPart.allReply) (by
      intro p hp; cases p with
      | server q => exact serverPart_same_of_keeps hm4.keeps q (by intro hq; simp at hq; rcases hq with rfl | rfl <;> simp at hp)
      | reply q => cases q <;> simp [RespInvPart.allReply] at hp
      | phase => exact Nat.le_refl _) (by
      intro f htf; cases f <;> simp [RespInvFld.Touched, RespInvFld.reads, RespInvPart.allReply] at htf
      · exact g4
      · exact ⟨_, hpush (branch_cont hcf1), allFrom_add hf3 hfx (by simp [rank]), open_add _ ho3⟩)
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun _ => answerInv, fun _ _ impossible => by cases impossible⟩
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨fun h => (by cases h), fun a l hal => ?_⟩
    simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
    obtain ⟨rfl, rfl⟩ := hal
    refine ⟨answerInv, m', hm'v, ⟨hm'len.symm, fun st h' => ?_⟩⟩
    rw [hs4, hst3, ok.injEq] at h'; subst h'
    rw [e1]; exact hatm

theorem dname_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (d at_ len : Usize) (hd : d.val < s.records_len.val)
    (hdk : ∀ hj : d.val < (recordRows MI s).length, ((recordRows MI s)[d.val]'hj).kind = responder.store.DNAME)
    (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.dname MI s rp d at_ len = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
  obtain ⟨done, next⟩ := dname_answer_inv MI hlaw hI d at_ len hd hdk hn h
  exact ⟨fun complete => (done complete).mono (by simp [rank]), next⟩

/-! ## One name -/

theorem best_zone_lt (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (x : Slice U8) (a : Usize) (cls : U16) (b : Usize)
    (h : responder.store.Server.best_zone MI s x a cls = ok (some b)) : b.val < s.zones_len.val := by
  have hg' := hg.toW MI none
  obtain ⟨hb, -⟩ := DnsResponderStore.best_zone_spec MI hlaw hg' x a cls _ none 0#usize 0#usize _ le_rfl
    (fun _ h => by cases h) h b rfl
  rw [DnsResponderStore.zoneRows_length MI hg'] at hb; exact hb

private theorem ds_zone_loop_lt (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (best : Usize) (hb : best.val < s.zones_len.val)
    (a : Usize) (stage : Slice U8) (cls : U16) (outer z : Usize) (fuel : Nat)
    (hbound : s.zones_len.val ≤ outer.val + fuel)
    (h : responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len
      s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
      s.arenas.stage s.arenas.sections s.scratch best a stage cls outer = ok z) :
    z.val < s.zones_len.val := by
  induction fuel generalizing outer with
  | zero =>
    have hstop : ¬ outer < s.zones_len := by simp only [UScalar.lt_equiv]; omega
    rw [responder.resolve.Server.ds_zone_loop.eq_1] at h
    simp only [hstop, ↓reduceIte, ok.injEq] at h
    exact h ▸ hb
  | succ fuel ih =>
    rw [responder.resolve.Server.ds_zone_loop.eq_1] at h
    by_cases hlt : outer < s.zones_len
    · have hlt' : outer.val < s.zones_len.val := by simpa only [UScalar.lt_equiv] using hlt
      let loop := responder.resolve.Server.ds_zone_loop MI s.zones_len s.records_len s.blocked_len
        s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
        s.arenas.stage s.arenas.sections s.scratch best a stage cls
      obtain ⟨next, hn, hnext⟩ := DnsResponderStore.next_ok loop outer
        (DnsResponderStore.records_room hlt')
      have hcontinue : (do let i ← outer + 1#usize; loop i) = ok z → z.val < s.zones_len.val := by
        rw [hnext]
        exact ih next (by omega)
      simp only [hlt, ↓reduceIte] at h
      split at h
      · obtain ⟨zone, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨cut, -, h⟩ := bind_eq_ok h
          cases cut with
          | none => exact hcontinue h
          | some i =>
            obtain ⟨owns, -, h⟩ := bind_eq_ok h
            split at h
            · rw [ok.injEq] at h
              exact h ▸ hlt'
            · exact hcontinue h
        · exact hcontinue h
      · exact hcontinue h
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      exact h ▸ hb

theorem ds_zone_lt (MI : responder.Memory M Z R B O S X)
    {s : responder.Server M Z R B O S X} (best : Usize) (hb : best.val < s.zones_len.val)
    (qtype : U16) (a : Usize) (z : Usize)
    (h : responder.resolve.Server.ds_zone MI s best qtype a = ok z) : z.val < s.zones_len.val := by
  unfold responder.resolve.Server.ds_zone at h
  split at h
  · rw [ok.injEq] at h
    exact h ▸ hb
  · obtain ⟨stage, -, h⟩ := bind_eq_ok h
    obtain ⟨zone, -, h⟩ := bind_eq_ok h
    obtain ⟨octets, -, h⟩ := bind_eq_ok h
    obtain ⟨same, -, h⟩ := bind_eq_ok h
    split at h
    · exact ds_zone_loop_lt MI s best hb a stage zone.class 0#usize z s.zones_len.val (by omega) h
    · rw [ok.injEq] at h
      exact h ▸ hb

theorem NameIn.head {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {a l : Usize} (h : NameIn MI s rp a l) (c : U16) (aa b : Bool) :
    NameIn MI s { rp with rcode := c, aa := aa, blocked := b } a l := h

/-- One name of the answer (RFC 1034 4.3.2 steps 2 and 3) keeps the
invariant. -/
theorem one_name_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (at_ len : Usize) (hn : NameIn MI s rp at_ len) (first : Bool) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
  unfold responder.resolve.Server.one_name at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact stepOk_done MI (Inv.head hI responder.write.SERVFAIL rp.aa rp.blocked)
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  obtain ⟨zone, hzone, h⟩ := bind_eq_ok h
  obtain ⟨m, hmv, hml, hmat⟩ := hn
  obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
  split at h
  · split at h
    · obtain ⟨⟨s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      unfold responder.resolve.Server.outside at h1
      obtain ⟨st1, -, h1⟩ := bind_eq_ok h1
      obtain ⟨b1, -, h1⟩ := bind_eq_ok h1
      split at h1
      · simp only [ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact stepOk_done MI (hI.head _ rp.aa true)
      · simp only [ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact stepOk_done MI (hI.head _ rp.aa rp.blocked)
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact stepOk_done MI hI
  rename_i best
  have hbz := best_zone_lt MI hlaw hI.good st at_ _ best hzone
  obtain ⟨z, hz, h⟩ := bind_eq_ok h
  have hzl := ds_zone_lt MI best hbz _ _ z hz
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  have hn : NameIn MI s rp at_ len := ⟨m, hmv, hml, hmat⟩
  have hb1 : ∀ (b1 : Bool), Inv MI config held .Answer s { rp with aa := b1 } := fun b1 =>
    hI.head rp.rcode b1 rp.blocked
  split at h
  · obtain ⟨b1, -, h⟩ := bind_eq_ok h
    obtain ⟨b2, -, h⟩ := bind_eq_ok h
    split at h
    · exact node_inv MI hlaw (hb1 b1) z at_ len hzl (hn.head rp.rcode b1 rp.blocked) h
    · obtain ⟨b3, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := negative_inv MI hlaw (hb1 b1) (by simp [rank]) z hzl _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_done MI (hn1 (branch_cont hcf)).1
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_res MI config held _ _ hr2
      · obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
        split at h
        · exact absent_inv MI hlaw (hb1 b1) z at_ len hzl (hn.head rp.rcode b1 rp.blocked) ask h
        · rename_i d
          obtain ⟨hj, y, _hdas⟩ := dname_above_some MI hlaw hI.good z st at_ m rest hmv hrest d ho1
          have hdl := _hdas.in_records; have hk := _hdas.kind_dname
          exact dname_inv MI hlaw (hb1 b1) d at_ len hdl (fun hj' => hk) (hn.head rp.rcode b1 rp.blocked) h
  · obtain ⟨b1, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨b2, -, h⟩ := bind_eq_ok h
      exact node_inv MI hlaw (hb1 b2) z at_ len hzl (hn.head rp.rcode b2 rp.blocked) h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, -, -, hn1⟩ := referral_inv MI hlaw hI (by simp [rank]) z _ h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_done MI (hn1 (branch_cont hcf))
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_res MI config held _ _ hr2

/-! ## The lookup -/

theorem follow_loop_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (ask : responder.Ask) (turns : Usize) :
    ∀ m (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize) (first : Bool)
      (turn : Usize) r s' rp', turns.val - turn.val ≤ m → Inv MI config held .Answer s rp →
      NameIn MI s rp at_ len →
      responder.resolve.Server.follow_loop MI s rp ask at_ len first turns turn = ok (r, s', rp') →
      r = .Ok .Done → Inv MI config held .Extra s' rp' := by
  intro m
  induction m with
  | zero =>
    intro s rp at_ len first turn r s' rp' hn hI hat h hr
    rw [responder.resolve.Server.follow_loop] at h
    simp only [lt_false (by omega : turns.val ≤ turn.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases hr
  | succ m ih =>
    intro s rp at_ len first turn r s' rp' hn hI hat h hr
    rw [responder.resolve.Server.follow_loop] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hs1 := one_name_inv MI hlaw hI at_ len hat first ask h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rename_i val
        have hr1 := branch_cont hcf
        split at h
        · rename_i nx nl
          obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
          have := add_one_val ht1
          obtain ⟨I1, hn1⟩ := hs1.2 nx nl hr1
          exact ih s1 rp1 nx nl false t1 r s' rp' (by omega) I1 hn1 h hr
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact hs1.1 hr1
        · rename_i ma ml
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          cases hr
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        cases hr
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      cases hr

/-- A reply with no record yet stands for no RR. -/
theorem built_empty (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (st : Slice U8)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (rows : Slice fictionet_proto_dns.dns_message.Record)
    (hrows : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows)
    (hstg : rp.staged.val ≤ st.length) (h1 : 1 ≤ rows.length)
    (hA : rp.answers.val = 0) (hN : rp.authorities.val = 0) (hG : rp.glue.val = 0) (hE : rp.extra.val = 0) :
    Built MI s rp Secs.empty := by
  have := optN_le rp
  exact ⟨st, rows, {
    stage_ref := hst, sections_ref := hrows, staged_le := hstg,
    answers_len := by simp [Secs.empty, hA], authorities_len := by simp [Secs.empty, hN],
    glue_len := by simp [Secs.empty, hG], extra_len := by simp [Secs.empty, hE],
    sections_fit := by omega,
    answers_flat := by simp [Secs.empty, hA, List.slice],
    authorities_flat := by simp [Secs.empty, hA, hN, List.slice],
    glue_flat := by simp [Secs.empty, hA, hN, hG, List.slice],
    extra_flat := by simp [Secs.empty, hA, hN, hG, hE, List.slice] }⟩

/-- The shared invariant of the zone lookup: when `Server::follow` completes
an answer from a reply with no record yet whose question's name is staged at
the stage's front, the store invariant still holds and the reply's rows
stand for RRs (`Built`) each from the zones held (`FromZones`): a held RR
with a followed name as owner, a held SOA with the negative TTL, or a CNAME
made from a held DNAME. -/
theorem follow_from_zones (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (rp : responder.write.Reply) (ask : responder.Ask)
    (hb : Built MI s rp Secs.empty) (hq : NameIn MI s rp 0#usize rp.qname_len)
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.follow MI s rp ask = ok (.Ok .Done, s', rp')) :
    DnsResponderStore.StoreGood MI config s' ∧ (dataOf MI s').held = (dataOf MI s).held ∧
      ∃ L, Built MI s' rp' L ∧ AllFrom (dataOf MI s).held L := by
  unfold responder.resolve.Server.follow at h
  obtain ⟨sec, -, h⟩ := bind_eq_ok h
  obtain ⟨turns, -, h⟩ := bind_eq_ok h
  have I0 : Inv MI config (dataOf MI s).held .Answer s rp :=
    Inv.ofFields fun f => by
      cases f with
      | good => exact hg
      | data => rfl
      | rows => exact ⟨Secs.empty, hb, ⟨fun x hx => by simp [Secs.all, Secs.empty] at hx, fun x hx => by simp [Secs.empty] at hx⟩, ⟨rfl, rfl, rfl⟩⟩
  have _hs1 := follow_loop_inv MI hlaw ask turns _ s rp 0#usize rp.qname_len true 0#usize _ s' rp'
    le_rfl I0 hq h rfl
  have g := _hs1.good; have d := _hs1.data; obtain ⟨L, hb', hf, -⟩ := _hs1.rows
  exact ⟨g, d, L, ⟨hb', hf⟩⟩

end DnsResponderLookupBuilt

#print axioms DnsResponderLookupBuilt.follow_from_zones
