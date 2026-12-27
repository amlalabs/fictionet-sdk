import DnsEncWalkDefs
import DnsName
import DnsTail
import DnsRData

/-! # The encoder's pass over RDATA: the steps the tail formats share

`DataRule::new` for a layout whose names come first, the octets of a
fixed skip and of a tail as `Clean` runs (`plain_byte` on a `Names` rule
with nothing left to take is `TailRule::byte`), and the `WalkPath`
assembly for one name field (after no skip or after two skipped octets)
and for RDATA with no name field. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncWalk

theorem usize_val (n : Nat) (h : n ≤ Usize.max) : (⟨BitVec.ofNat _ n⟩ : Usize).val = n :=
  DnsRData.mkUsize_val n h

theorem octs_zero_tails (bytes : Slice U8) (a : Nat) : octs bytes a 0 = [] := by
  simp [octs]

theorem octs_length_tails (bytes : Slice U8) (a n : Nat) (h : a + n ≤ bytes.val.length) :
    (octs bytes a n).length = n := by
  simp only [octs, List.length_take, List.length_drop]
  omega

/-- A bind that returns `ok` took an `ok` from its first action. -/
theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {t : β}
    (h : (x >>= f) = ok t) : ∃ a, x = ok a ∧ f a = ok t := by
  cases x with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k => simp [vis_not_ok] at h
  | div => simp at h

/-- `plain_byte` on a name-free `Names` rule with nothing left to take is
`TailRule::byte`. -/
theorem plain_byte_tail (tr tr1 : dns_message.TailRule) (sc : dns_message.NameScan) (b : U8)
    (a : Usize) (h : dns_message.TailRule.byte tr b = ok (core.result.Result.Ok (), tr1)) :
    dns_message.DataRule.plain_byte (.Names 0#u8 0#u8 tr sc) b a =
      ok (core.result.Result.Ok (), .Names 0#u8 0#u8 tr1 sc) := by
  simp [DnsChars.dataRule_plain_byte_eq, h, Library.result_branch_ok]

/-- A skipped octet of a `Names` rule (`DataRule::plain_byte` takes it off
the skip). -/
theorem plain_byte_skip2 (lf : U8) (tr : dns_message.TailRule) (sc : dns_message.NameScan)
    (b : U8) (a : Usize) :
    dns_message.DataRule.plain_byte (.Names 2#u8 lf tr sc) b a =
      ok (core.result.Result.Ok (), .Names 1#u8 lf tr sc) := by
  have h : core.num.U8.saturating_sub 2#u8 1#u8 = 1#u8 :=
    UScalar.eq_of_val_eq (by rw [DnsName.u8_sat_sub_val]; rfl)
  simp [DnsChars.dataRule_plain_byte_eq, h]

theorem sat_sub_one : core.num.U8.saturating_sub 1#u8 1#u8 = 0#u8 :=
  UScalar.eq_of_val_eq (by rw [DnsName.u8_sat_sub_val]; rfl)

theorem plain_byte_skip1 (lf : U8) (tr : dns_message.TailRule) (sc : dns_message.NameScan)
    (b : U8) (a : Usize) :
    dns_message.DataRule.plain_byte (.Names 1#u8 lf tr sc) b a =
      ok (core.result.Result.Ok (), .Names 0#u8 lf tr sc) := by
  simp [DnsChars.dataRule_plain_byte_eq, sat_sub_one]

/-- A name-free tail with every octet accepted is a `Clean` run from the
`Names` rule with nothing left, to the rule after the octets. -/
theorem clean_tail_tails (sc : dns_message.NameScan) : ∀ (x : List U8)
    (tr tr' : dns_message.TailRule) (a : Usize),
    a.val + x.length ≤ Usize.max → List.foldlM DnsTail.tstep (.Ok tr) x = ok (.Ok tr') →
    Clean (.Names 0#u8 0#u8 tr sc) a x (.Names 0#u8 0#u8 tr' sc) := by
  intro x
  induction x with
  | nil =>
    intro tr tr' a _ h
    simp only [List.foldlM_nil, pure, Pure.pure, Result.ok.injEq,
      core.result.Result.Ok.injEq] at h
    subst h
    exact Clean.nil _ _
  | cons b xs ih =>
    intro tr tr' a hlen h
    rw [List.foldlM_cons] at h
    obtain ⟨st, hst, hrest⟩ := bind_ok_inv h
    simp only [DnsTail.tstep] at hst
    obtain ⟨⟨res, tr1⟩, hb, hm⟩ := bind_ok_inv hst
    cases res with
    | Err e =>
      have hst' : core.result.Result.Err e = st := Result.ok_injective hm
      subst hst'
      rw [DnsTail.fold_err] at hrest
      cases Result.ok_injective hrest
    | Ok u =>
      cases u
      have hst' : core.result.Result.Ok tr1 = st := Result.ok_injective hm
      subst hst'
      have hlen' : a.val + 1 ≤ Usize.max := by
        simp only [List.length_cons] at hlen; omega
      have ha1 := DnsRData.mkUsize_val (a.val + 1) hlen'
      have hrest' : (DnsRData.mkUsize (a.val + 1)).val + xs.length ≤ Usize.max := by
        rw [ha1]; simp only [List.length_cons] at hlen; omega
      exact Clean.cons _ a (DnsRData.mkUsize (a.val + 1)) b xs _ _
        (fun e h' => by cases h')
        (by rw [DnsChars.dataRule_at_name_eq]; rfl)
        (plain_byte_tail tr tr1 sc b a hb) ha1 (ih tr1 tr' _ hrest' hrest)

/-- Two skipped octets (the SVCB target offset) are a `Clean` run to a `Names`
rule with no skip left. -/
theorem clean_skip2 (lf : U8) (tr : dns_message.TailRule) (sc : dns_message.NameScan)
    (a : Usize) (xs : List U8) (ha : a.val + 2 ≤ Usize.max) (hx : xs.length = 2) :
    Clean (.Names 2#u8 lf tr sc) a xs (.Names 0#u8 lf tr sc) := by
  match xs, hx with
  | [b0, b1], _ =>
    have ha1 := DnsRData.mkUsize_val (a.val + 1) (by omega)
    have ha2 := DnsRData.mkUsize_val (a.val + 2) (by omega)
    refine Clean.cons _ a (DnsRData.mkUsize (a.val + 1)) b0 [b1] _ _
      (fun e h' => by cases h')
      (by rw [DnsChars.dataRule_at_name_eq]; rfl)
      (plain_byte_skip2 lf tr sc b0 a) ha1 ?_
    exact Clean.cons _ (DnsRData.mkUsize (a.val + 1)) (DnsRData.mkUsize (a.val + 2)) b1 [] _ _
      (fun e h' => by cases h')
      (by rw [DnsChars.dataRule_at_name_eq]; rfl)
      (plain_byte_skip1 lf tr sc b1 _) (by rw [ha1, ha2]) (Clean.nil _ _)

/-- The `Names` rule with one name field taken at `u`: the rule left is
name-free, with the same tail. -/
theorem name_taken_names (tr : dns_message.TailRule) (sc : dns_message.NameScan) (u : Usize) :
    ∃ sc1 : dns_message.NameScan,
      dns_message.DataRule.name_taken (.Names 0#u8 1#u8 tr sc) u =
        ok (.Names 0#u8 0#u8 tr sc1) := by
  obtain ⟨sc1, hs⟩ : ∃ sc1, dns_message.NameScan.new u sc.compressed = ok sc1 := ⟨_, DnsName.nameScan_new_eq _ _⟩
  refine ⟨sc1, ?_⟩
  simp [DnsChars.dataRule_name_taken_eq, hs, sat_sub_one]

/-- A format whose names come first, after its skip: `DataRule::new` takes
it as a `Names` rule over the layout's skip and name count, with the tail
rule `tr` that checks what follows the names. -/
theorem new_layout (kind cls : U16) (len off : Usize) (L : dns_message.DataLayout)
    (tr : dns_message.TailRule)
    (hk1 : kind ≠ 1#u16) (hk11 : kind ≠ 11#u16) (hk13 : kind ≠ 13#u16) (hk16 : kind ≠ 16#u16)
    (hk28 : kind ≠ 28#u16) (hk35 : kind ≠ 35#u16) (hk38 : kind ≠ 38#u16)
    (hk41 : kind ≠ 41#u16)
    (hl : dns_message.rdata_layout kind cls = ok (some L))
    (htr : dns_message.TailRule.new L.tail = ok tr)
    (hoff : off.val + L.skip.val ≤ Usize.max) :
    ∃ ns : dns_message.NameScan, dns_message.DataRule.new kind cls len off =
      ok (core.result.Result.Ok (.Names L.skip L.names tr ns)) := by
  rw [DnsRData.dataRule_new_nonchars kind cls len off hk41 hk13 hk16]
  have h1 : ¬ (cls = 1#u16 ∧ ((kind = 1#u16 ∧ len ≠ 4#usize) ∨
      (kind = 28#u16 ∧ len ≠ 16#usize) ∨ (kind = 11#u16 ∧ len < 5#usize))) := by
    rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact hk1 h
    · exact hk28 h
    · exact hk11 h
  have h38 : ¬ (cls = 1#u16 ∧ kind = 38#u16) := fun h => hk38 h.2
  rw [ite_eq_right h1, ite_eq_right h38, ite_eq_right hk35]
  have hval : (core.convert.num.FromUsizeU8.from L.skip).val = L.skip.val := by
    rw [core.convert.num.FromUsizeU8.from_val_eq]
  obtain ⟨z, hz, -⟩ := DnsName.usize_add_some off (core.convert.num.FromUsizeU8.from L.skip)
    (by rw [hval]; omega)
  obtain ⟨ns, hns⟩ : ∃ ns, dns_message.NameScan.new z L.compressed = ok ns := ⟨_, DnsName.nameScan_new_eq _ _⟩
  refine ⟨ns, ?_⟩
  simp only [hl, htr, bind_ok, lift, hz, core.option.Option.ok_or, Library.result_branch_ok,
    hns]

/-- A whole pass over RDATA as one name-free run: no name field, the tail
rule taking every octet and accepting at its end (`p = e`). -/
theorem walk_whole (bytes : Slice U8) (s e : Nat) (tr tr' : dns_message.TailRule)
    (sc : dns_message.NameScan) (r0 : dns_message.DataRule)
    (hr0 : r0 = .Names 0#u8 0#u8 tr sc) (hse : s ≤ e) (hE : e ≤ bytes.val.length)
    (hEu : e ≤ Usize.max)
    (hfold : List.foldlM DnsTail.tstep (.Ok tr) (octs bytes s (e - s)) = ok (.Ok tr'))
    (hfin : dns_message.TailRule.finish tr' = ok (.Ok ())) :
    WalkPath bytes s e r0 := by
  subst hr0
  refine ⟨e, e, 0, .Names 0#u8 0#u8 tr' sc, .Names 0#u8 0#u8 tr' sc,
    .Names 0#u8 0#u8 tr' sc, by norm_num, hse, le_refl e, ?_, Or.inl rfl,
    NamesPath.nil e _, fun _ => by rw [DnsChars.dataRule_at_name_eq]; rfl, ?_, ?_⟩
  · exact clean_tail_tails sc (octs bytes s (e - s)) tr tr' ⟨BitVec.ofNat _ s⟩
      (by rw [usize_val s (by omega), octs_length_tails bytes s (e - s) (by omega)]; omega) hfold
  · rw [Nat.sub_self, octs_zero_tails]
    exact Clean.nil _ _
  · simp only [DnsChars.dataRule_finish_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact hfin

/-- One name field after no skip: `DataRule::new` takes it at RDATA's start,
and the tail after the name is accepted by `tr'`. -/
theorem walk_name0 (bytes : Slice U8) (s e p1 : Nat) (n : Dns.Name) (t : Dns.Table)
    (tr tr' : dns_message.TailRule) (sc : dns_message.NameScan)
    (r0 : dns_message.DataRule) (hr0 : r0 = .Names 0#u8 1#u8 tr sc)
    (hp1 : p1 ≤ e) (hE : e ≤ bytes.val.length) (hEu : e ≤ Usize.max)
    (hd : Dns.decodeName (spec bytes) [] e s = .ok (n, p1, t))
    (hfold : List.foldlM DnsTail.tstep (.Ok tr) (octs bytes p1 (e - p1)) = ok (.Ok tr'))
    (hfin : dns_message.TailRule.finish tr' = ok (.Ok ())) :
    WalkPath bytes s e r0 := by
  subst hr0
  have hu : p1 ≤ Usize.max := by omega
  obtain ⟨sc1, htk⟩ := name_taken_names tr sc ⟨BitVec.ofNat _ p1⟩
  have hlen : (octs bytes p1 (e - p1)).length = e - p1 := octs_length_tails bytes p1 (e - p1) (by omega)
  have hc := clean_tail_tails sc1 (octs bytes p1 (e - p1)) tr tr' ⟨BitVec.ofNat _ p1⟩
    (by rw [usize_val p1 hu, hlen]; omega) hfold
  refine ⟨s, p1, 1, .Names 0#u8 1#u8 tr sc, .Names 0#u8 0#u8 tr sc1,
    .Names 0#u8 0#u8 tr' sc1, by norm_num, le_refl s, hp1, ?_, Or.inr (by rw [DnsChars.dataRule_at_name_eq]; rfl), ?_,
    fun _ => by rw [DnsChars.dataRule_at_name_eq]; rfl, hc, ?_⟩
  · rw [Nat.sub_self, octs_zero_tails]
    exact Clean.nil _ _
  · exact NamesPath.cons 0 _ _ _ s p1 p1 n t (by rw [DnsChars.dataRule_at_name_eq]; rfl) hd hu htk (NamesPath.nil p1 _)
  · simp only [DnsChars.dataRule_finish_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact hfin

/-- One name field after two skipped octets (SVCB's SvcPriority): the name
starts at `s + 2`. -/
theorem walk_name2 (bytes : Slice U8) (s e p1 : Nat) (n : Dns.Name) (t : Dns.Table)
    (tr tr' : dns_message.TailRule) (sc : dns_message.NameScan)
    (r0 : dns_message.DataRule) (hr0 : r0 = .Names 2#u8 1#u8 tr sc)
    (hs2 : s + 2 ≤ e) (hp1 : p1 ≤ e) (hE : e ≤ bytes.val.length) (hEu : e ≤ Usize.max)
    (hd : Dns.decodeName (spec bytes) [] e (s + 2) = .ok (n, p1, t))
    (hfold : List.foldlM DnsTail.tstep (.Ok tr) (octs bytes p1 (e - p1)) = ok (.Ok tr'))
    (hfin : dns_message.TailRule.finish tr' = ok (.Ok ())) :
    WalkPath bytes s e r0 := by
  subst hr0
  have hu : p1 ≤ Usize.max := by omega
  obtain ⟨sc1, htk⟩ := name_taken_names tr sc ⟨BitVec.ofNat _ p1⟩
  have hlen : (octs bytes p1 (e - p1)).length = e - p1 := octs_length_tails bytes p1 (e - p1) (by omega)
  have hc := clean_tail_tails sc1 (octs bytes p1 (e - p1)) tr tr' ⟨BitVec.ofNat _ p1⟩
    (by rw [usize_val p1 hu, hlen]; omega) hfold
  have hskip : Clean (.Names 2#u8 1#u8 tr sc) ⟨BitVec.ofNat _ s⟩ (octs bytes s (s + 2 - s))
      (.Names 0#u8 1#u8 tr sc) := by
    rw [show s + 2 - s = 2 by omega]
    have hx : (octs bytes s 2).length = 2 := octs_length_tails bytes s 2 (by omega)
    exact clean_skip2 1#u8 tr sc _ _ (by rw [usize_val s (by omega)]; omega) hx
  refine ⟨s + 2, p1, 1, .Names 0#u8 1#u8 tr sc, .Names 0#u8 0#u8 tr sc1,
    .Names 0#u8 0#u8 tr' sc1, by norm_num, by omega, hp1, hskip, Or.inr (by rw [DnsChars.dataRule_at_name_eq]; rfl), ?_,
    fun _ => by rw [DnsChars.dataRule_at_name_eq]; rfl, hc, ?_⟩
  · exact NamesPath.cons 0 _ _ _ (s + 2) p1 p1 n t (by rw [DnsChars.dataRule_at_name_eq]; rfl) hd hu htk (NamesPath.nil p1 _)
  · simp only [DnsChars.dataRule_finish_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact hfin

end DnsEncWalk
