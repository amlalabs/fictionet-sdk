import DnsEngine.Lemmas.Responder.Lookup.Built.Steps
import DnsEngine.Effect.Zones.Skip
import DnsEngine.Effect.Message.Octet
import DnsEngine.Effect.Responder.Resolve.DsZone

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

/-- The walk of `zones::skip` over the first labels of a name in place. -/
theorem skip_walk (x : Slice Std.U8) (nlim : Std.Usize) :
    ∀ (m : Nat) (n : Dns.Name) (here k : Std.Usize) (rest : Dns.Bytes),
      k.val + m = nlim.val →
      m ≤ n.length →
      (∀ l ∈ n, Dns.Label.Valid l) →
      (x.val.drop here.val).map u8b = Dns.Name.flat n ++ rest →
      ∃ pos, DnsEffect.Zones.Skip x nlim here k pos ∧
        (x.val.drop pos.val).map u8b = Dns.Name.flat (n.drop m) ++ rest := by
  intro m
  induction m with
  | zero =>
    intro n here k rest hkm _ _ hx
    exact ⟨here, .done (by omega), by simpa using hx⟩
  | succ m ih =>
    intro n here k rest hkm hle hv hx
    cases n with
    | nil => simp at hle
    | cons l ls =>
      have hl := hv l (List.mem_cons_self ..)
      have hx' : (x.val.drop here.val).map u8b =
          l.length.toUInt8 :: (l ++ (Dns.Name.flat ls ++ rest)) := by
        rw [hx, name_flat_cons', List.cons_append, List.append_assoc]
      have hstep : here.val + (l.length + 1) ≤ x.val.length := by
        have := congrArg List.length hx'
        simp [List.length_map, List.length_drop] at this; omega
      have hx_lt : here.val < x.val.length := by omega
      have hoct : message.octet x here = ok (x.val[here.val]'hx_lt) :=
        DnsEffect.Message.octet_of_lt hx_lt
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
      obtain ⟨i2, -, hi2v⟩ := usize_add_ok' (UScalar.cast .Usize (x.val[here.val]'hx_lt)) 1#usize (by
        have := hl.2; scalar_tac)
      obtain ⟨here1, -, hhere1v⟩ := usize_add_ok' here i2 (by simp at hi2v; scalar_tac)
      obtain ⟨k1, -, hk1v⟩ := usize_add_ok' k 1#usize (by scalar_tac)
      have hsum : here1.val = here.val + (l.length + 1) := by simp at hi2v hhere1v; omega
      have hx_next : (x.val.drop here1.val).map u8b = Dns.Name.flat ls ++ rest := by
        have hd := congrArg (List.drop (l.length + 1)) hx'
        rw [← List.map_drop, List.drop_drop] at hd
        simp only [List.drop_succ_cons, List.drop_append_of_le_length (le_refl _),
          List.drop_length, List.nil_append] at hd
        rw [hsum, hd]
      obtain ⟨pos, hpos, hpos_drop⟩ := ih ls here1 k1 rest
        (by simp at hk1v; omega) (by simp at hle; omega)
        (fun a ha => hv a (List.mem_cons_of_mem _ ha)) hx_next
      exact ⟨pos, .label (by omega) hoct (by rw [hsum, hxtag]; omega) (by simpa using hk1v) hpos,
        by simpa using hpos_drop⟩

/-- `zones::skip`: past the first `k` labels of a name in place. -/
theorem skip_spec (x : Slice Std.U8) (a k : Std.Usize) (n : Dns.Name) (rest : Dns.Bytes)
    (hk : k.val ≤ n.length) (hv : ∀ l ∈ n, Dns.Label.Valid l)
    (hx : (x.val.drop a.val).map u8b = Dns.Name.flat n ++ rest) :
    ∃ pos, zones.skip x a k = ok pos ∧ (x.val.drop pos.val).map u8b = Dns.Name.flat (n.drop k.val) ++ rest := by
  obtain ⟨pos, h, hd⟩ := skip_walk x k k.val n a 0#usize rest (by simp) hk hv hx
  exact ⟨pos, (DnsEffect.Zones.skip_effect x a k pos).mpr h, hd⟩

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
  obtain ⟨-, -, hfits, -⟩ := (DnsResponderStore.rowOk_rrFits hrow hlim).1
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

/-- `stage_again`'s copy writes the `len` octets from `fr` after `at_`, one
at a time. -/
theorem again_copy_content {fr len at_ : Usize} {out0 : Slice U8} (hfr : fr.val + len.val ≤ at_.val)
    (ho : at_.val + len.val ≤ out0.length) {i : Usize} {out out' : Slice U8}
    (w : DnsEffect.Responder.Write.AgainCopy fr len at_ i out out') :
    i.val ≤ len.val → out.val = DnsResponderEcho.copied out0.val out0.val fr.val at_.val i.val →
      out'.val = DnsResponderEcho.copied out0.val out0.val fr.val at_.val len.val := by
  have ho' : at_.val + len.val ≤ out0.val.length := ho
  induction w with
  | @done i out stop => intro hi hout; rw [hout, show i.val = len.val by omega]
  | @step i next out out1 r b more read inside write succ rest ih =>
    intro hi hout
    have hlen : out.val.length = out0.val.length := by
      rw [hout]; exact DnsResponderEcho.copied_length _ _ _ _ _ (by omega) (by omega)
    have hk : fr.val + i.val < out.val.length := by omega
    have hb : b = out0.val[fr.val + i.val]'(by omega) := by
      rw [List.getElem?_eq_getElem hk, Option.some.injEq] at read
      rw [← read, List.getElem_of_eq hout, DnsResponderEcho.copied_getElem _ _ _ _ _ (by omega) (by omega)]
      have hc : ¬ (at_.val ≤ fr.val + i.val ∧ fr.val + i.val < at_.val + i.val) := by omega
      simp only [hc, ↓reduceDIte]
    apply ih (by omega)
    rw [write, hout, hb, succ]
    exact DnsResponderEcho.copied_set out0.val out0.val fr.val at_.val i.val (by omega) (by omega)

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
  cases (DnsEffect.Responder.Write.stage_again_effect MI s rp fr len (some a) s' rp').mp h with
  | @copied out0 out1 back0 i view source room copy grown =>
    rw [hm, ok.injEq, Prod.mk.injEq] at view
    obtain ⟨e1, e2⟩ := view
    subst e1 e2
    have hv' := again_copy_content (out0 := st) source room copy (by simp) (by simp [DnsResponderEcho.copied])
    have hl1 : out1.length = st.length := by
      simp only [Slice.length]; rw [hv']
      exact DnsResponderEcho.copied_length _ _ _ _ _ (by simp [Slice.length] at *; omega)
        (by simp [Slice.length] at *; omega)
    refine ⟨back out1, out1, i, {
      server_eq := rfl, stage_ref := hback out1 hl1, len_eq := hl1, at_eq := rfl,
      reply_eq := rfl, staged_val := grown, src_le := source, dst_le := by omega, prefix_eq := ?_ }⟩
    have h3 : rp.staged.val ≤ st.length := by omega
    rw [hv', grown]
    unfold DnsResponderEcho.copied
    have hst1 : (st.val.take rp.staged.val).length = rp.staged.val := by
      simp only [List.length_take, Slice.length] at h3 ⊢; omega
    have hst2 : ((st.val.drop fr.val).take len.val).length = len.val := by
      simp only [List.length_take, List.length_drop, Slice.length] at h3 room ⊢; omega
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

/-- The parts of a `dname` prefix, by name. -/
structure ShapeParts (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (d at_ : Usize) (row : responder.RecordRow) (pre : Usize) (st o : Slice U8)
    (above labels up skipped : Usize) : Prop where
  read : responder.store.Server.record MI s d = ok row
  view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st
  octets : responder.store.Server.octets MI s = ok o
  ownerLabels : zones.labels o row.owner = ok above
  nameLabels : zones.labels st at_ = ok labels
  up_ : labels.val = up.val + above.val
  skipped_eq : zones.skip st at_ up = ok skipped
  prefix_ : skipped.val = pre.val + at_.val

theorem shape_parts {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {d at_ : Usize} {row : responder.RecordRow} {pre : Usize}
    (h : DnsEffect.Responder.Resolve.Dname.Shape MI s d at_ row pre) :
    ∃ st o above labels, ∃ up skipped, ShapeParts MI s d at_ row pre st o above labels up skipped := by
  cases h with
  | mk read view octets ownerLabels nameLabels up_ hskip prefix_ =>
    exact ⟨_, _, _, Exists.intro _ (Exists.intro _ (Exists.intro _
      (ShapeParts.mk read view octets ownerLabels nameLabels up_ hskip prefix_)))⟩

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
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  cases (DnsEffect.Responder.Resolve.dname_effect MI s rp d at_ len r s' rp').mp h with
  | onceFull once => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | long once shape newLen tooLong =>
    obtain ⟨-, hadd1⟩ := add_once_inv MI hlaw hI d hd once
    exact ⟨fun _ => (hadd1 rfl).head _ _ _, fun _ _ h => (by cases h)⟩
  | @short s1 s2 rp1 rp2 row pre i3 res once shape newLen fits tail =>
  obtain ⟨-, hadd1⟩ := add_once_inv MI hlaw hI d hd once
  have hm1 := add_once_moves MI hlaw rp.staged.val Ls s rp d le_rfl hLs once
  have I1 := hadd1 rfl
  have hn1 := hn.moves hm1 hlaw
  obtain ⟨st1, o, above, labels, _hp⟩ := shape_parts shape
  obtain ⟨up, skipped, sp⟩ := _hp
  have read := sp.read; have hst1 := sp.view; have hoc := sp.octets; have nameLabels := sp.nameLabels
  have up_ := sp.up_; have skip := sp.skipped_eq; have prefix_ := sp.prefix_
  rw [hm1.keeps.record, hrec, ok.injEq] at read
  subst read
  -- the name at `at_`, its labels and the octets of its first `up` labels
  obtain ⟨n0, hn0v, hn0l, hn0at⟩ := hn1
  obtain ⟨rest, hrest⟩ := drop_of_at (hn0at st1 hst1)
  obtain ⟨iv, hiv, hivv⟩ := DnsEngineNames.zones_labels_rfc st1 at_ n0 rest hn0v hrest
  rw [nameLabels, ok.injEq] at hiv
  subst hiv
  obtain ⟨pos, hpos, hposd⟩ := skip_spec st1 at_ up n0 rest (by omega) hn0v.1 hrest
  rw [skip, ok.injEq] at hpos
  subst hpos
  have hflat := flat_split n0 up.val
  have hfl0 : 0 < (Dns.Name.flat (n0.drop up.val)).length := by simp [flat_eq]
  have hpre_len : pre.val = (encs (n0.take up.val)).length := by
    have e1 := congrArg List.length hrest
    have e2 := congrArg List.length hposd
    rw [hflat] at e1
    simp only [List.length_map, List.length_drop, List.length_append] at e1 e2
    omega
  have hA : wireOf ((st1.val.drop at_.val).take pre.val) = encs (n0.take up.val) := by
    have : wireOf ((st1.val.drop at_.val).take pre.val) =
        ((st1.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv)).take pre.val := by
      simp [wireOf, List.map_take]
    rw [this, hrest, hflat, List.append_assoc, hpre_len, List.take_left]
  have hov : octetsOf MI s = wireOf o.val := by
    obtain ⟨oc', hoc', hov⟩ := DnsResponderStore.octets_ok MI hlaw s
    have hoc1 : responder.store.Server.octets MI s1 = responder.store.Server.octets MI s := by
      obtain ⟨t1, t2, he, _hr5⟩ := hm1.keeps; obtain ⟨-, -⟩ := _hr5; rw [he]; rfl
    rw [hoc1, hoc', ok.injEq] at hoc; rw [hov, hoc]
  have hB : wireOf ((o.val.drop ((recordRows MI s)[d.val]'hil).data.val).take
      ((recordRows MI s)[d.val]'hil).data_len.val) = t.flat := by
    rw [wireOf_seg, ← hov, hrow.flat, hyt]
    simp [Dns.flatRData]
  have htl : t.flat.length = ((recordRows MI s)[d.val]'hil).data_len.val := by
    rw [← hB, wireOf_length, List.length_take, List.length_drop]
    have := hrow.data; have := hI.good.sizes.octets
    have : (octetsOf MI s).length = o.val.length := by rw [hov, wireOf_length]
    omega
  have hi3le : i3.val ≤ 255 := by rw [DnsEffect.Responder.Names.NAME_MAX_val] at fits; exact fits
  obtain ⟨Ls1, hLs1⟩ := stageLen_of MI hlaw s1
  cases tail with
  | againFull again => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | dataFull again stage => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | @pushed nm a3 e de s3 s4 s5 rp3 rp4 rp5 rec r0 again stage nameEnd dataEnd built push =>
  obtain ⟨t2, st2, i', _hsap⟩ :=
    stage_again_prefix MI hlaw s1 rp1 at_ pre st1 hst1 again
  have hs2 := _hsap.server_eq; have hst2 := _hsap.stage_ref; have hl2 := _hsap.len_eq; have hnm := _hsap.at_eq
  have hrp2 := _hsap.reply_eq; have hi'v := _hsap.staged_val; have hfit2 := _hsap.src_le; have hi'le := _hsap.dst_le
  have hP2 := _hsap.prefix_eq
  obtain ⟨hm2, -, -⟩ := stage_again_moves MI hlaw s1 rp1 at_ pre rp1.staged.val le_rfl Ls1 hLs1 again
  have I2 := inv_staged hlaw I1 (stage_again_shape MI hlaw s1 rp1 at_ pre again) hm2
    (fun a ha st h' => by rw [hst1, ok.injEq] at h'; subst h'; rw [hrp2]; exact hi'le)
  subst hs2 hrp2 hnm
  have hoc2 : MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref
      ({ s1 with arenas := { s1.arenas with stage := t2 } } : responder.Server M Z R B O S X).arenas.octets =
      ok o := hoc
  obtain ⟨t3, st3, hs3, _hr4⟩ := stage_octets_prefix MI hlaw _ _ _ _ st2 hst2
    (by rw [hl2]; exact hi'le) o hoc2 stage
  obtain ⟨hst3, hl3, hc3⟩ := _hr4
  have hm3 := (stage_octets_moves MI hlaw _ { rp1 with staged := i' } _ _ i'.val le_rfl _
    (hm2.keeps.stageLen hLs1 hlaw) stage).1
  rcases hc3 with ⟨ho3, -, -⟩ | ⟨ho3, hfit3, hroom3, _hr9⟩
  · cases ho3
  obtain ⟨i'', hi''v, hrp3, hP3⟩ := _hr9
  have I3 := inv_restage hlaw I2 t3 i'' (by rw [← hrp3]; exact hs3 ▸ hm3) (fun st h' => by
    rw [hst2, ok.injEq] at h'; subst h'; rw [hi''v]; exact hroom3)
  subst hs3 hrp3
  -- the staged octets
  obtain ⟨L1, ⟨st1', rows1, _hba⟩, -⟩ := I1.rows
  have hst1' := _hba.stage_ref; have hstg1 := _hba.staged_le
  rw [hst1, ok.injEq] at hst1'; subst hst1'
  have hP1l : (st1.val.take rp1.staged.val).length = rp1.staged.val := by
    simp only [List.length_take, Slice.length] at hstg1 ⊢; omega
  set SA := (st1.val.drop at_.val).take pre.val with hAdef
  set SB := (o.val.drop ((recordRows MI s)[d.val]'hil).data.val).take
    ((recordRows MI s)[d.val]'hil).data_len.val with hBdef
  have hP : st3.val.take i''.val = st1.val.take rp1.staged.val ++ (SA ++ SB) := by
    rw [hP3, hP2, List.append_assoc]
  set m' : Dns.Name := n0.take up.val ++ t with hm'
  have hm'flat : m'.flat = wireOf (SA ++ SB) := by
    rw [hm', flat_append, wireOf_append, hA, hB]
  have hm'len : m'.flat.length = i3.val := by
    rw [hm'flat, wireOf_length, List.length_append, hAdef, hBdef, ← wireOf_length, hA,
      ← wireOf_length (List.take _ _), hB, htl, ← hpre_len, newLen]
  have hm'v : m'.Valid := by
    refine valid_append (fun l hl => hn0v.1 l (List.mem_of_mem_take hl)) htv.1 (by rw [← hm', hm'len]; exact hi3le)
  have hatm : Dns.Wire.At (wireOf (st3.val.take i''.val)) rp1.staged.val m'.flat := by
    rw [hP, hm'flat]
    have := at_mid (st1.val.take rp1.staged.val) (SA ++ SB) []
    rwa [List.append_nil, hP1l] at this
  have hp13 : st1.val.take rp1.staged.val <+: st3.val.take i''.val := by rw [hP]; exact List.prefix_append _ _
  have hi''v' : i''.val = rp1.staged.val + i3.val := by simp only at hi''v; rw [hi''v, hi'v, newLen]; omega
  let x : Dns.RR := {
    «name» := n0,
    type := fin16 responder.store.CNAME,
    rclass := fin16 ((recordRows MI s)[d.val]'hil).«class»,
    ttlRaw := fin32 ((recordRows MI s)[d.val]'hil).ttl,
    rdata := .cname m' }
  have hx : ∀ st : Slice U8, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t3 = ok st →
      RowFlat (st.val.take i''.val) rec x := by
    intro st h'
    rw [hst3, ok.injEq] at h'; subst h'
    exact {
      not_opt := by rw [built.kind, DnsResponderStore.CNAME_val]; decide
      type_eq := by rw [built.kind]; rfl
      class_eq := by rw [built.class_]; rfl
      ttl_eq := by rw [built.ttl]; rfl
      name_end := by
        show rec.name.wire.end.val = rec.name.wire.start.val + n0.flat.length
        rw [built.name_end, built.name_start, nameEnd, hn0l]
      name_at := by
        show Dns.Wire.At _ rec.name.wire.start.val n0.flat
        rw [built.name_start]; exact at_prefix hp13 (hn0at st1 hst1)
      data_end := by
        show rec.data.end.val = rec.data.start.val + m'.flat.length
        rw [built.data_end, built.data_start, dataEnd, hm'len, newLen]; omega
      data_at := by
        show Dns.Wire.At _ rec.data.start.val (Dns.flatRData (.cname m'))
        rw [built.data_start]; exact hatm
      data_le := by
        show rec.data.end.val ≤ (st3.val.take i''.val).length
        rw [built.data_end, hP, List.length_append, hP1l, ← wireOf_length (SA ++ SB), ← hm'flat, hm'len,
          dataEnd, newLen]
        omega
      name_valid := hn0v
      rdata_fits := by
        show Dns.Wire.RData.Fits (Dns.rdataFormat (fin16 responder.store.CNAME).val _) (.cname m')
        rw [DnsResponderStore.fin16_val, DnsResponderStore.CNAME_val, rdataFormat_cname]; exact hm'v
    }
  have g3 := I3.good
  have d3 := I3.data
  have _hs3 := I3; obtain ⟨L3, hb3, hf3, ho3⟩ := _hs3.rows
  have _hpb := push_built MI hlaw _ _ L3 .Answer _ x hb3 ho3 hx push
  have e1 := _hpb.staged; have hpush := _hpb.built_ok
  have hm4 := push_moves MI hlaw _ _ .Answer _ 0 (Nat.zero_le _) push
  obtain ⟨g4, d4⟩ := keeps_good MI hm4.keeps g3
  have hfx : FromZones held x := by
    obtain ⟨-, hcl, htt⟩ := DnsResponderStore.rrOf_fields hrow.rr
    refine Or.inr (Or.inr ⟨y, hyh, hy39, ⟨?_, ?_, ?_, ⟨m', rfl, hm'v⟩⟩⟩)
    · show (fin16 responder.store.CNAME).val = 5
      rw [DnsResponderStore.fin16_val, DnsResponderStore.CNAME_val]
    · show fin16 _ = y.rclass; rw [hcl]
    · show fin32 _ = y.ttlRaw; rw [htt]
  have hs4 : s'.arenas.stage = t3 := by
    obtain ⟨_, rows3, _hba3⟩ := hb3
    have hrows3 := _hba3.sections_ref
    obtain ⟨t4, he, -⟩ := push_spec MI hlaw _ _ .Answer _ rows3 hrows3 push
    rw [he]
  cases r0 with
  | Err u => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | Ok u =>
  have answerInv : Inv MI config held .Answer s' rp' :=
    Inv.frame I3 (.server .stage :: .server .sections :: RespInvPart.allReply) (by
      intro p hp; cases p with
      | server q => exact serverPart_same_of_keeps hm4.keeps q (by intro hq; simp at hq; rcases hq with rfl | rfl <;> simp at hp)
      | reply q => cases q <;> simp [RespInvPart.allReply] at hp
      | phase => exact Nat.le_refl _) (by
      intro f htf; cases f <;> simp [RespInvFld.Touched, RespInvFld.reads, RespInvPart.allReply] at htf
      · exact g4
      · exact ⟨_, hpush rfl, allFrom_add hf3 hfx (by simp [rank]), open_add _ ho3⟩)
  refine ⟨fun _ => answerInv, fun a l hal => ?_⟩
  obtain ⟨rfl, rfl⟩ := dnameStep_next hal
  refine ⟨answerInv, ?_⟩
  refine ⟨m', hm'v, hm'len.symm, fun st h' => ?_⟩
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

/-- The walk of `ds_zone` answers a zone row. -/
theorem ds_walk_lt {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {best at_ : Usize} {st : Slice U8} {cls : U16} {outer z : Usize} (hb : best.val < s.zones_len.val)
    (w : DnsEffect.Responder.Resolve.DsZone.Walk MI s best at_ st cls outer z) : z.val < s.zones_len.val := by
  induction w with
  | done past => exact hb
  | self lt isBest step rest ih => exact ih
  | other lt notBest del step rest ih => exact ih
  | found lt notBest del => exact lt

theorem ds_zone_lt (MI : responder.Memory M Z R B O S X)
    {s : responder.Server M Z R B O S X} (best : Usize) (hb : best.val < s.zones_len.val)
    (qtype : U16) (a : Usize) (z : Usize)
    (h : responder.resolve.Server.ds_zone MI s best qtype a = ok z) : z.val < s.zones_len.val := by
  cases (DnsEffect.Responder.Resolve.ds_zone_effect MI s best qtype a z).mp h with
  | notDs notDs => exact hb
  | notOrigin isDs view zone octets origin => exact hb
  | walked isDs view zone octets origin walk => exact ds_walk_lt hb walk

theorem NameIn.head {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {a l : Usize} (h : NameIn MI s rp a l) (c : U16) (aa b : Bool) :
    NameIn MI s { rp with rcode := c, aa := aa, blocked := b } a l := h

/-- The zone `one_name` looks in is a zone row, and the stage it reads the
name from. -/
theorem zoned_facts (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) {rp : responder.write.Reply} {at_ : Usize}
    {first : Bool} {st : Slice U8} {z : Usize} {o : Option Usize}
    (zoned : DnsEffect.Responder.Resolve.OneName.Zoned MI s rp at_ first st z o) :
    z.val < s.zones_len.val ∧ MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st := by
  cases zoned with
  | mk look ds cut =>
    cases look with
    | mk followed noLoop view best =>
      exact ⟨ds_zone_lt MI _ (best_zone_lt MI hlaw hg _ _ _ _ best) _ _ _ ds, view⟩

/-- One name of the answer (RFC 1034 4.3.2 steps 2 and 3) keeps the
invariant. -/
theorem one_name_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (at_ len : Usize) (hn : NameIn MI s rp at_ len) (first : Bool) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
  have hb1 : ∀ (b1 : Bool), Inv MI config held .Answer s { rp with aa := b1 } := fun b1 =>
    hI.head rp.rcode b1 rp.blocked
  cases (DnsEffect.Responder.Resolve.one_name_effect MI s rp at_ len first ask r s' rp').mp h with
  | loop followed isLoop => exact stepOk_done MI (Inv.head hI responder.write.SERVFAIL rp.aa rp.blocked)
  | outsideFirst look isFirst outside =>
    obtain ⟨rfl, run⟩ := (DnsEffect.Responder.Resolve.outside_effect MI _ _ rp _ at_).mp outside
    cases run with
    | blocked view isBlocked => exact stepOk_done MI (hI.head _ rp.aa true)
    | refused view notBlocked => exact stepOk_done MI (hI.head _ rp.aa rp.blocked)
  | outsideLater look notFirst => exact stepOk_done MI hI
  | node zoned exists_ node =>
    obtain ⟨hzl, -⟩ := zoned_facts MI hlaw hI.good zoned
    exact node_inv MI hlaw (hb1 _) _ at_ len hzl (hn.head rp.rcode _ rp.blocked) node
  | nodata zoned noData held neg =>
    obtain ⟨hzl, -⟩ := zoned_facts MI hlaw hI.good zoned
    obtain ⟨-, hn1⟩ := negative_inv MI hlaw (hb1 _) (by simp [rank]) _ hzl _ neg
    exact stepOk_doneOr MI (fun h => (hn1 h).1)
  | absent zoned noData notHeld noDname absent =>
    obtain ⟨hzl, -⟩ := zoned_facts MI hlaw hI.good zoned
    exact absent_inv MI hlaw (hb1 _) _ at_ len hzl (hn.head rp.rcode _ rp.blocked) ask absent
  | @dname st z d res s1 rp1 zoned noData notHeld above dname =>
    obtain ⟨hzl, hst⟩ := zoned_facts MI hlaw hI.good zoned
    obtain ⟨m, hmv, hml, hmat⟩ := hn
    obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
    obtain ⟨hj, y, _hdas⟩ := dname_above_some MI hlaw hI.good z st at_ m rest hmv hrest d above
    have hdl := _hdas.in_records; have hk := _hdas.kind_dname
    exact dname_inv MI hlaw (hb1 _) d at_ len hdl (fun hj' => hk)
      (NameIn.head ⟨m, hmv, hml, hmat⟩ rp.rcode _ rp.blocked) dname
  | dsAtCut zoned atCut isDs node =>
    obtain ⟨hzl, -⟩ := zoned_facts MI hlaw hI.good zoned
    exact node_inv MI hlaw (hb1 _) _ at_ len hzl (hn.head rp.rcode _ rp.blocked) node
  | referral zoned atCut notDs ref =>
    obtain ⟨hzl, -⟩ := zoned_facts MI hlaw hI.good zoned
    obtain ⟨-, -, -, hn1⟩ := referral_inv MI hlaw hI (by simp [rank]) _ _ ref
    exact stepOk_doneOr MI hn1

/-! ## The lookup -/

/-- The walk of `follow` over its turns keeps the invariant to a complete
answer. -/
theorem follow_walk_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ask : responder.Ask} {turns : Usize}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {turn : Usize} {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Follow.Walk MI ask turns s rp at_ len first turn r s' rp') :
    Inv MI config held .Answer s rp → NameIn MI s rp at_ len → r = .Ok .Done →
      Inv MI config held .Extra s' rp' := by
  induction w with
  | next lt one step rest ih =>
    intro hI hat hr
    obtain ⟨I1, hn1⟩ := (one_name_inv MI hlaw hI _ _ hat _ ask one).2 _ _ rfl
    exact ih I1 hn1 hr
  | done lt one => intro hI hat _; exact (one_name_inv MI hlaw hI _ _ hat _ ask one).1 rfl
  | missing lt one => intro _ _ hr; cases hr
  | full lt one => intro _ _ hr; cases hr
  | out past => intro _ _ hr; cases hr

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
  have I0 : Inv MI config (dataOf MI s).held .Answer s rp :=
    Inv.ofFields fun f => by
      cases f with
      | good => exact hg
      | data => rfl
      | rows => exact ⟨Secs.empty, hb, ⟨fun x hx => by simp [Secs.all, Secs.empty] at hx, fun x hx => by simp [Secs.empty] at hx⟩, ⟨rfl, rfl, rfl⟩⟩
  cases (DnsEffect.Responder.Resolve.follow_effect MI s rp ask _ s' rp').mp h with
  | mk view turns_ walk =>
    have _hs1 := follow_walk_inv MI hlaw walk I0 hq rfl
    have g := _hs1.good; have d := _hs1.data; obtain ⟨L, hb', hf, -⟩ := _hs1.rows
    exact ⟨g, d, L, ⟨hb', hf⟩⟩

end DnsResponderLookupBuilt

#print axioms DnsResponderLookupBuilt.follow_from_zones
