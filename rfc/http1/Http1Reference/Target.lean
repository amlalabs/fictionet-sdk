import Http1Reference.Ip
import Http1Reference.Ip.Theorems2
import Http1Reference.Version

/-!
# Authority, absolute-URI, request-target, Host and the request-line
(RFC 3986 3, 3.2, 4.3; RFC 9110 4.1, 7.2; RFC 9112 3, 3.2)

Each parser reads its input once from the front: a scanner reads one component
and hands what follows to the next. Nothing is read twice, except that the
request-line is first cut at its two SP into three words and the target word is
then parsed on its own.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-! ## host and port -/

/-- `[ ":" port ]` as it is written. -/
def portTail : Option Bytes → Bytes
  | some p => bColon :: p
  | none => []

/-- host at the front and what follows it: an IP-literal when the input begins
with "[", otherwise the longest reg-name. -/
def scanHost (s : Bytes) : Option (Bytes × Bytes) :=
  if startsBracket s then scanIpLiteral s else spanPct isRegChar s

/-- `host [ ":" port ]` at the front: the host, the port when a ":" follows the
host, and what follows them. The port is read to its last digit. -/
def scanHostPort (s : Bytes) : Option (Bytes × Option Bytes × Bytes) :=
  match scanHost s with
  | none => none
  | some (h, []) => some (h, none, [])
  | some (h, c :: r) =>
    if c == bColon then some (h, some (r.takeWhile isDigit), r.dropWhile isDigit)
    else some (h, none, c :: r)

/-- What may follow an authority inside a URI: the end, "/" or "?". -/
def isAuthEnd : Bytes → Bool
  | [] => true
  | x :: _ => x == bSlash || x == bQuestion

theorem authEnd_cases {rest : Bytes} (h : isAuthEnd rest = true) :
    rest = [] ∨ ∃ x r, rest = x :: r ∧ (x = bSlash ∨ x = bQuestion) := by
  cases rest with
  | nil => exact Or.inl rfl
  | cons x r => exact Or.inr ⟨x, r, rfl, by simpa [isAuthEnd] using h⟩

theorem authEnd_pctStop {p : Byte → Bool} (h1 : p bSlash = false) (h2 : p bQuestion = false)
    {rest : Bytes} (h : isAuthEnd rest = true) : PctStop p rest := by
  rcases authEnd_cases h with rfl | ⟨x, r, rfl, rfl | rfl⟩
  · exact pctStop_nil p
  · exact pctStop_cons h1 (by decide) r
  · exact pctStop_cons h2 (by decide) r

theorem regName_run {h : Bytes} : regName h ↔ pctAll isRegChar h = true := (regNameB_iff h).symm

theorem scanHost_sound {s h r : Bytes} (hs : scanHost s = some (h, r)) :
    s = h ++ r ∧ host h ∧
      (startsBracket s = false → pctAll isRegChar h = true ∧ PctStop isRegChar r) := by
  unfold scanHost at hs
  cases hb : startsBracket s with
  | true =>
    rw [hb] at hs
    obtain ⟨h1, h2⟩ := scanIpLiteral_sound hs
    exact ⟨h1, (host_iff h).mpr (Or.inl h2), fun hc => by cases hc⟩
  | false =>
    rw [hb] at hs
    obtain ⟨h1, h2, h3⟩ := spanPct_sound _ _ _ _ hs
    exact ⟨h1, (host_iff h).mpr (Or.inr (regName_run.mpr h2)), fun _ => ⟨h2, h3⟩⟩

theorem scanHost_lit {h : Bytes} (hl : ipLiteral h) (r : Bytes) :
    scanHost (h ++ r) = some (h, r) := by
  have hb : startsBracket (h ++ r) = true := by
    obtain ⟨t, rfl⟩ := ipLiteral_starts hl
    rfl
  unfold scanHost
  rw [hb]
  exact scanIpLiteral_complete hl r

theorem scanHost_reg {h r : Bytes} (hh : pctAll isRegChar h = true) (hr : PctStop isRegChar r)
    (hb : startsBracket (h ++ r) = false) : scanHost (h ++ r) = some (h, r) := by
  unfold scanHost
  rw [hb]
  exact spanPct_append regChar_not_pct hh hr

theorem scanHostPort_sound {s h : Bytes} {p : Option Bytes} {rest : Bytes}
    (hs : scanHostPort s = some (h, p, rest)) :
    s = h ++ portTail p ++ rest ∧ host h ∧ (∀ d, p = some d → d.all isDigit = true) ∧
      (startsBracket s = false → pctAll isRegChar h = true) := by
  unfold scanHostPort at hs
  cases hsh : scanHost s with
  | none => simp [hsh] at hs
  | some q =>
    obtain ⟨h0, r0⟩ := q
    obtain ⟨e, hh, hreg⟩ := scanHost_sound hsh
    rw [hsh] at hs
    cases r0 with
    | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      exact ⟨by simpa [portTail] using e, hh, fun d hd => (by cases hd), fun hb => (hreg hb).1⟩
    | cons c r =>
      by_cases hc : c = bColon
      · subst hc
        simp only [beq_self_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        refine ⟨?_, hh, ?_, fun hb => (hreg hb).1⟩
        · rw [e]
          simp [portTail, List.takeWhile_append_dropWhile]
        · intro d hd
          cases hd
          exact takeWhile_all _ _
      · have hc' : (c == bColon) = false := by simpa using hc
        simp only [hc', Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        exact ⟨by simpa [portTail] using e, hh, fun d hd => (by cases hd), fun hb => (hreg hb).1⟩

/-- A host and port followed by the end, "/" or "?" are read whole. -/
theorem scanHostPort_complete {h : Bytes} {p : Option Bytes} {rest : Bytes} (hh : host h)
    (hp : ∀ d, p = some d → d.all isDigit = true) (hend : isAuthEnd rest = true) :
    scanHostPort (h ++ portTail p ++ rest) = some (h, p, rest) := by
  have hstopP : PctStop isRegChar (portTail p ++ rest) := by
    cases p with
    | none => exact authEnd_pctStop (by decide) (by decide) hend
    | some d => exact pctStop_cons (by decide) (by decide) _
  have hnb : startsBracket (portTail p ++ rest) = false := by
    cases p with
    | none => rcases authEnd_cases hend with rfl | ⟨x, r, rfl, rfl | rfl⟩ <;> rfl
    | some d => rfl
  have hsh : scanHost (h ++ (portTail p ++ rest)) = some (h, portTail p ++ rest) := by
    rcases (host_iff h).mp hh with hl | hr
    · exact scanHost_lit hl _
    · exact scanHost_reg (regName_run.mp hr) hstopP
        (run_not_bracket (by decide) (regName_run.mp hr) hnb)
  rw [List.append_assoc]
  unfold scanHostPort
  rw [hsh]
  cases p with
  | none =>
    rcases authEnd_cases hend with rfl | ⟨x, r, rfl, hx⟩
    · rfl
    · have hxc : (x == bColon) = false := by rcases hx with rfl | rfl <;> rfl
      simp [portTail, hxc]
  | some d =>
    have hsp := span_exact (p := isDigit) (rest := rest) (by
      intro x r hr
      rcases authEnd_cases hend with h0 | ⟨y, r', h1, hy⟩
      · rw [h0] at hr
        cases hr
      · rw [h1] at hr
        cases hr
        rcases hy with rfl | rfl <;> rfl) d (hp d rfl)
    simp [portTail, hsp.1, hsp.2]

/-! ## Host -/

/-- Host = uri-host [ ":" port ] (RFC 9110 7.2). -/
def hostValueB (s : Bytes) : Bool :=
  match scanHostPort s with
  | some (_, _, []) => true
  | _ => false

theorem hostValue_iff (s : Bytes) :
    hostValue s ↔ ∃ h p, s = h ++ portTail p ∧ host h ∧ (∀ d, p = some d → d.all isDigit = true) := by
  constructor
  · rintro ⟨h, y, rfl, hh, hy | ⟨a, b, rfl, ha, hb⟩⟩
    · cases hy
      exact ⟨h, none, rfl, hh, fun d hd => by cases hd⟩
    · cases ha
      exact ⟨h, some b, rfl, hh, fun d hd => by cases hd; exact (portB_iff _).mpr hb⟩
  · rintro ⟨h, p, rfl, hh, hp⟩
    cases p with
    | none => exact ⟨h, [], rfl, hh, Or.inl rfl⟩
    | some d =>
      exact ⟨h, bColon :: d, rfl, hh, Or.inr ⟨[bColon], d, rfl, rfl, (portB_iff d).mp (hp d rfl)⟩⟩

theorem hostValueB_iff (s : Bytes) : hostValueB s = true ↔ hostValue s := by
  rw [hostValue_iff]
  constructor
  · intro h
    unfold hostValueB at h
    cases hs : scanHostPort s with
    | none => simp [hs] at h
    | some q =>
      obtain ⟨h0, p, rest⟩ := q
      cases rest with
      | cons _ _ => simp [hs] at h
      | nil =>
        obtain ⟨e, hh, hp, _⟩ := scanHostPort_sound hs
        exact ⟨h0, p, by simpa using e, hh, hp⟩
  · rintro ⟨h, p, rfl, hh, hp⟩
    have := scanHostPort_complete (rest := []) hh hp rfl
    simp only [List.append_nil] at this
    simp [hostValueB, this]

/-! ## authority -/

theorem option_all_iff {p : Bytes → Bool} {P : Bytes → Prop} (h : ∀ x, p x = true ↔ P x)
    (o : Option Bytes) : o.all p = true ↔ ∀ x, o = some x → P x := by
  cases o with
  | none => simp
  | some x => simp [h]

def authorityValidB (a : Authority) : Bool :=
  a.userinfo.all userinfoB && hostB a.host && a.port.all portB

theorem authorityValidB_iff (a : Authority) : authorityValidB a = true ↔ a.Valid := by
  unfold authorityValidB Authority.Valid
  rw [Bool.and_eq_true, Bool.and_eq_true, option_all_iff userinfoB_iff, option_all_iff portB_iff,
    hostB_iff, and_assoc]

/-- authority at the front, up to the end, a "/" or a "?", and what follows it.

The octets before an "@" are userinfo, and until the "@" is seen they read as a
reg-name and a port as well. So the scanner reads `host [ ":" port ]` first. If
the authority ends there, that was the host. Otherwise it reads on to the "@":
what it has read was the start of the userinfo, and `host [ ":" port ]` follows
the "@". An IP-literal is never userinfo ("[" is not a userinfo octet). -/
def scanAuthority (s : Bytes) : Option (Authority × Bytes) :=
  match scanHostPort s with
  | none => none
  | some (h, p, rest) =>
    if isAuthEnd rest then some (⟨none, h, p⟩, rest)
    else if startsBracket s then none
    else
      match spanPct isUserChar rest with
      | some (u, c :: r2) =>
        if c == bAt then
          match scanHostPort r2 with
          | some (h2, p2, rest2) =>
            if isAuthEnd rest2 then some (⟨some (h ++ portTail p ++ u), h2, p2⟩, rest2) else none
          | none => none
        else none
      | _ => none

/-- authority = [ userinfo "@" ] host [ ":" port ] (RFC 3986 3.2). -/
def parseAuthority (s : Bytes) : Option Authority :=
  match scanAuthority s with
  | some (a, []) => some a
  | _ => none

theorem render_authority (a : Authority) :
    a.render = (match a.userinfo with | some u => u ++ [bAt] | none => []) ++ a.host ++
      portTail a.port := by
  obtain ⟨u, h, p⟩ := a
  cases p <;> rfl

theorem reg_user (x : Byte) (h : isRegChar x = true) : isUserChar x = true := by
  unfold isRegChar at h
  unfold isUserChar
  rw [h]
  rfl

theorem digit_user (x : Byte) (h : isDigit x = true) : isUserChar x = true := by
  simp [isUserChar, isUnreserved, h]

theorem scanAuthority_sound {s : Bytes} {a : Authority} {rest : Bytes}
    (hs : scanAuthority s = some (a, rest)) :
    s = a.render ++ rest ∧ a.Valid ∧ isAuthEnd rest = true := by
  unfold scanAuthority at hs
  cases h1 : scanHostPort s with
  | none => simp [h1] at hs
  | some q =>
    obtain ⟨h, p, r0⟩ := q
    obtain ⟨e, hh, hp, hreg⟩ := scanHostPort_sound h1
    rw [h1] at hs
    by_cases hend : isAuthEnd r0 = true
    · simp only [hend, ite_true, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      refine ⟨?_, ⟨fun u hu => (by cases hu), hh, fun d hd => (portB_iff d).mp (hp d hd)⟩, hend⟩
      rw [render_authority]
      simpa using e
    · cases hb : startsBracket s with
      | true => simp [hend, hb] at hs
      | false =>
        cases h2 : spanPct isUserChar r0 with
        | none => simp [hend, hb, h2] at hs
        | some q2 =>
          obtain ⟨u, r1⟩ := q2
          cases r1 with
          | nil => simp [hend, hb, h2] at hs
          | cons c r2 =>
            by_cases hc : c = bAt
            · subst hc
              cases h3 : scanHostPort r2 with
              | none => simp [hend, hb, h2, h3] at hs
              | some q3 =>
                obtain ⟨h', p', r3⟩ := q3
                by_cases hend3 : isAuthEnd r3 = true
                · obtain ⟨e3, hh3, hp3, _⟩ := scanHostPort_sound h3
                  obtain ⟨e2, hu, _⟩ := spanPct_sound _ _ _ _ h2
                  have hpt : pctAll isUserChar (portTail p) = true := by
                    cases p with
                    | none => rfl
                    | some d =>
                      show pctAll isUserChar (bColon :: d) = true
                      rw [pctAll_cons_pos (by decide)]
                      exact pctAll_of_all digit_user d (hp d rfl)
                  have key : pctAll isUserChar (h ++ portTail p ++ u) = true :=
                    pctAll_append userChar_not_pct
                      (pctAll_append userChar_not_pct
                        (pctAll_mono reg_user userChar_not_pct _ (hreg hb)) hpt) hu
                  simp [hend, hb, h2, h3, hend3] at hs
                  obtain ⟨rfl, rfl⟩ := hs
                  refine ⟨?_, ⟨?_, hh3, fun d hd => (portB_iff d).mp (hp3 d hd)⟩, hend3⟩
                  · rw [render_authority, e, e2, e3]
                    simp
                  · intro w hw
                    cases hw
                    exact (userinfoB_iff _).mp (by simp only [List.append_assoc] at key; exact key)
                · simp [hend, hb, h2, h3, hend3] at hs
            · simp [hend, hb, h2, hc] at hs

/-- A run of a larger class is a run of a smaller class, read to its longest
extent, followed by more of the larger. -/
theorem pctRun_split {p q : Byte → Bool}
    (hp : p bPercent = false) (hq : q bPercent = false) :
    ∀ u, pctAll q u = true →
      ∃ h r, u = h ++ r ∧ pctAll p h = true ∧ PctStop p r ∧ pctAll q r = true := by
  refine pctAll_ind (p := q)
    (motive := fun u => ∃ h r, u = h ++ r ∧ pctAll p h = true ∧ PctStop p r ∧ pctAll q r = true)
    ⟨[], [], rfl, rfl, pctStop_nil p, rfl⟩ ?_ ?_
  · rintro x t hx ht ⟨h, r, rfl, hh, hr, hqr⟩
    cases hpx : p x with
    | true => exact ⟨x :: h, r, rfl, by rw [pctAll_cons_pos hpx]; exact hh, hr, hqr⟩
    | false =>
      refine ⟨[], x :: (h ++ r), rfl, rfl, pctStop_cons hpx ?_ _,
        by rw [pctAll_cons_pos hx]; exact ht⟩
      rintro rfl
      rw [hq] at hx
      cases hx
  · rintro h1 h2 t hh1 hh2 _ ⟨h, r, rfl, hh, hr, hqr⟩
    exact ⟨bPercent :: h1 :: h2 :: h, r, rfl, by rw [pctAll_pct hp]; simp [hh1, hh2, hh], hr, hqr⟩

/-- Userinfo before an "@" reads as a reg-name, then a port when a ":" comes,
then more userinfo. -/
theorem userinfo_prefix {u : Bytes} (hu : pctAll isUserChar u = true) (t : Bytes) :
    ∃ h p u', u = h ++ portTail p ++ u' ∧
      scanHostPort (u ++ bAt :: t) = some (h, p, u' ++ bAt :: t) ∧
      pctAll isUserChar u' = true ∧ startsBracket (u ++ bAt :: t) = false := by
  have hnb : startsBracket (u ++ bAt :: t) = false := run_not_bracket (by decide) hu rfl
  obtain ⟨h, r1, rfl, hh, hstop, hr1⟩ := pctRun_split regChar_not_pct userChar_not_pct u hu
  have hstop' : PctStop isRegChar (r1 ++ bAt :: t) := by
    cases r1 with
    | nil => exact pctStop_cons (by decide) (by decide) t
    | cons y r2 =>
      obtain ⟨a, b⟩ := hstop y r2 rfl
      exact pctStop_cons a b _
  have hsh : scanHost (h ++ (r1 ++ bAt :: t)) = some (h, r1 ++ bAt :: t) :=
    scanHost_reg hh hstop' (by rw [← List.append_assoc]; exact hnb)
  cases r1 with
  | nil =>
    refine ⟨h, none, [], by simp [portTail], ?_, rfl, hnb⟩
    simp only [List.append_nil, List.nil_append] at hsh ⊢
    unfold scanHostPort
    rw [hsh]
    rfl
  | cons y r2 =>
    obtain ⟨hy1, hy2⟩ := hstop y r2 rfl
    have hyc : y = bColon := by
      rcases pctAll_head hr1 with hy | hy
      · simp only [isUserChar, Bool.or_eq_true, beq_iff_eq] at hy
        rcases hy with hy | hy
        · have hreg : isRegChar y = true := by simpa [isRegChar] using hy
          rw [hy1] at hreg
          cases hreg
        · exact hy
      · exact absurd hy hy2
    subst hyc
    have hr2 : pctAll isUserChar r2 = true := by
      rw [pctAll_cons_pos (by decide)] at hr1
      exact hr1
    have e2 := List.takeWhile_append_dropWhile (p := isDigit) (l := r2)
    have hsp := span_append_stop (p := isDigit) r2 (x := bAt) (t := t) (by decide)
    refine ⟨h, some (r2.takeWhile isDigit), r2.dropWhile isDigit, ?_, ?_, ?_, hnb⟩
    · simp [portTail, e2]
    · have e : (h ++ bColon :: r2) ++ bAt :: t = h ++ ((bColon :: r2) ++ bAt :: t) := by simp
      rw [e]
      unfold scanHostPort
      rw [hsh]
      simp [hsp.1, hsp.2]
    · have h3 := pctAll_all_append digit_user (r2.takeWhile isDigit) (r2.dropWhile isDigit)
        (takeWhile_all _ _)
      rw [e2] at h3
      rw [← h3]
      exact hr2

/-- A valid authority followed by the end, "/" or "?" is read whole. -/
theorem scanAuthority_complete {a : Authority} {rest : Bytes} (ha : a.Valid)
    (hend : isAuthEnd rest = true) : scanAuthority (a.render ++ rest) = some (a, rest) := by
  obtain ⟨uo, h, p⟩ := a
  obtain ⟨hu, hh, hp⟩ := ha
  have hp' : ∀ d, p = some d → d.all isDigit = true := fun d hd => (portB_iff d).mpr (hp d hd)
  have h3 := scanHostPort_complete hh hp' hend
  rw [render_authority]
  cases uo with
  | none =>
    show scanAuthority ([] ++ h ++ portTail p ++ rest) = _
    rw [List.nil_append]
    unfold scanAuthority
    rw [h3]
    simp [hend]
  | some u =>
    have hu' : pctAll isUserChar u = true := (userinfoB_iff u).mpr (hu u rfl)
    obtain ⟨h0, p0, u', eu, hscan, hu2, hnb⟩ := userinfo_prefix hu' (h ++ portTail p ++ rest)
    have e : (u ++ [bAt]) ++ h ++ portTail p ++ rest = u ++ bAt :: (h ++ portTail p ++ rest) := by
      simp
    show scanAuthority ((u ++ [bAt]) ++ h ++ portTail p ++ rest) = _
    rw [e]
    have hne : isAuthEnd (u' ++ bAt :: (h ++ portTail p ++ rest)) = false := by
      cases u' with
      | nil => rfl
      | cons y r =>
        have hy : y ≠ bSlash ∧ y ≠ bQuestion := by
          rcases pctAll_head hu2 with hy | rfl
          · exact ⟨by rintro rfl; revert hy; decide, by rintro rfl; revert hy; decide⟩
          · exact ⟨by decide, by decide⟩
        simp [isAuthEnd, hy.1, hy.2]
    have hsp : spanPct isUserChar (u' ++ bAt :: (h ++ portTail p ++ rest)) =
        some (u', bAt :: (h ++ portTail p ++ rest)) :=
      spanPct_append userChar_not_pct hu2 (pctStop_cons (by decide) (by decide) _)
    subst eu
    unfold scanAuthority
    rw [hscan]
    have h3' : scanHostPort (h ++ (portTail p ++ rest)) = some (h, p, rest) := by
      rw [← List.append_assoc]
      exact h3
    simp only [List.append_assoc] at hne hnb hsp ⊢
    simp [hne, hnb, hsp, h3', hend]

theorem parseAuthority_iff (s : Bytes) (a : Authority) :
    parseAuthority s = some a ↔ a.Valid ∧ a.render = s := by
  constructor
  · intro h
    unfold parseAuthority at h
    cases hs : scanAuthority s with
    | none => simp [hs] at h
    | some q =>
      obtain ⟨a0, rest⟩ := q
      cases rest with
      | cons _ _ => simp [hs] at h
      | nil =>
        simp only [hs, Option.some.injEq] at h
        subst h
        obtain ⟨e, hv, _⟩ := scanAuthority_sound hs
        exact ⟨hv, by simpa using e.symm⟩
  · rintro ⟨hv, rfl⟩
    have := scanAuthority_complete (rest := []) hv rfl
    simp only [List.append_nil] at this
    simp [parseAuthority, this]

/-! ## absolute-URI -/

def absUriValidB (u : AbsUri) : Bool :=
  schemeB u.scheme &&
    (match u.authority with
     | some a => authorityValidB a && pathAbemptyB u.path
     | none => pathAbsoluteB u.path || pathRootlessB u.path || u.path.isEmpty) &&
    u.query.all queryB

theorem absUriValidB_iff (u : AbsUri) : absUriValidB u = true ↔ u.Valid := by
  obtain ⟨sch, auth, p, q⟩ := u
  cases auth with
  | some a =>
    simp only [absUriValidB, AbsUri.Valid, Bool.and_eq_true, schemeB_iff, authorityValidB_iff,
      pathAbemptyB_iff, option_all_iff queryB_iff, and_assoc]
  | none =>
    simp only [absUriValidB, AbsUri.Valid, Bool.and_eq_true, Bool.or_eq_true, schemeB_iff,
      pathAbsoluteB_iff, pathRootlessB_iff, List.isEmpty_iff, option_all_iff queryB_iff,
      and_assoc, or_assoc]

/-- `[ "?" query ]` as it is written. -/
def queryTail : Option Bytes → Bytes
  | some q => bQuestion :: q
  | none => []

/-- A path and `[ "?" query ]` to the end of the input: the longest run of path
octets, then nothing or a "?" and a query. The first "?" starts the query. -/
def scanPathQuery (s : Bytes) : Option (Bytes × Option Bytes) :=
  match spanPct isPathChar s with
  | some (p, []) => some (p, none)
  | some (p, c :: q) => if c == bQuestion && queryB q then some (p, some q) else none
  | none => none

theorem scanPathQuery_iff (s p : Bytes) (q : Option Bytes) :
    scanPathQuery s = some (p, q) ↔
      s = p ++ queryTail q ∧ pctAll isPathChar p = true ∧ (∀ x, q = some x → query x) := by
  constructor
  · intro h
    unfold scanPathQuery at h
    cases hsp : spanPct isPathChar s with
    | none => simp [hsp] at h
    | some pr =>
      obtain ⟨p0, r⟩ := pr
      obtain ⟨e, hp, _⟩ := spanPct_sound _ _ _ _ hsp
      rw [hsp] at h
      cases r with
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simpa [queryTail] using e, hp, fun x hx => by cases hx⟩
      | cons c r' =>
        by_cases hc : (c == bQuestion && queryB r') = true
        · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, hq⟩ := hc
          exact ⟨e, hp, fun x hx => by cases hx; exact (queryB_iff _).mp hq⟩
        · simp [hc] at h
  · rintro ⟨rfl, hp, hq⟩
    unfold scanPathQuery
    cases q with
    | none =>
      have h1 := spanPct_append (r := []) pathChar_not_pct hp (pctStop_nil _)
      show (match spanPct isPathChar (p ++ []) with
        | some (p, []) => some (p, none)
        | some (p, c :: q) => if c == bQuestion && queryB q then some (p, some q) else none
        | none => none) = _
      rw [h1]
    | some x =>
      have h1 := spanPct_append (r := bQuestion :: x) pathChar_not_pct hp
        (pctStop_cons (by decide) (by decide) x)
      show (match spanPct isPathChar (p ++ bQuestion :: x) with
        | some (p, []) => some (p, none)
        | some (p, c :: q) => if c == bQuestion && queryB q then some (p, some q) else none
        | none => none) = _
      rw [h1]
      simp [(queryB_iff x).mpr (hq x rfl)]

/-- What follows a leading "//". -/
def afterSlashes : Bytes → Option Bytes
  | a :: b :: r => if a == bSlash && b == bSlash then some r else none
  | _ => none

theorem afterSlashes_eq_some {s r : Bytes} (h : afterSlashes s = some r) :
    s = bSlash :: bSlash :: r := by
  cases s with
  | nil => simp [afterSlashes] at h
  | cons a t =>
    cases t with
    | nil => simp [afterSlashes] at h
    | cons b r' =>
      by_cases hc : (a == bSlash && b == bSlash) = true
      · simp only [afterSlashes, hc, ite_true, Option.some.injEq] at h
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hc
        rw [hc.1, hc.2, h]
      · simp [afterSlashes, hc] at h

theorem afterSlashes_cons (r : Bytes) : afterSlashes (bSlash :: bSlash :: r) = some r := by
  simp [afterSlashes]

theorem afterSlashes_none {s : Bytes} (h : ∀ r, s ≠ bSlash :: bSlash :: r) :
    afterSlashes s = none := by
  cases hx : afterSlashes s with
  | none => rfl
  | some r => exact absurd (afterSlashes_eq_some hx) (h r)

/-- The paths of a URI without an authority (path-absolute / path-rootless /
path-empty) are the runs of path octets that do not begin with "//". -/
theorem noAuthPath_iff (p : Bytes) :
    (pathAbsolute p ∨ pathRootless p ∨ p = []) ↔
      pctAll isPathChar p = true ∧ ∀ r, p ≠ bSlash :: bSlash :: r := by
  constructor
  · rintro (h | h | rfl)
    · obtain ⟨r0, rfl, h0 | h0⟩ := (pathAbsolute_iff p).mp h
      · subst h0
        exact ⟨by decide, fun r he => by cases (List.cons.inj he).2⟩
      · obtain ⟨y, r1, rfl, hy, hrun⟩ := (pathRootless_iff r0).mp h0
        refine ⟨by rw [pctAll_cons_pos slash_pathChar]; exact hrun, fun r he => ?_⟩
        exact hy (List.cons.inj (List.cons.inj he).2).1
    · obtain ⟨x, r0, rfl, hx, hrun⟩ := (pathRootless_iff p).mp h
      exact ⟨hrun, fun r he => hx (List.cons.inj he).1⟩
    · exact ⟨rfl, fun r he => by cases he⟩
  · rintro ⟨hrun, hns⟩
    cases p with
    | nil => exact Or.inr (Or.inr rfl)
    | cons x r0 =>
      by_cases hx : x = bSlash
      · subst hx
        refine Or.inl ((pathAbsolute_iff _).mpr ⟨r0, rfl, ?_⟩)
        cases r0 with
        | nil => exact Or.inl rfl
        | cons y r1 =>
          refine Or.inr ((pathRootless_iff _).mpr ⟨y, r1, rfl, ?_, ?_⟩)
          · rintro rfl
            exact hns r1 rfl
          · rw [pctAll_cons_pos slash_pathChar] at hrun
            exact hrun
      · exact Or.inr (Or.inl ((pathRootless_iff _).mpr ⟨x, r0, rfl, hx, hrun⟩))

/-- After an authority, the path is a path-abempty exactly when what follows the
authority is the end, "/" or "?". -/
theorem abempty_of_authEnd {p : Bytes} {q : Option Bytes}
    (hend : isAuthEnd (p ++ queryTail q) = true) (hrun : pctAll isPathChar p = true) :
    pathAbempty p := by
  cases p with
  | nil => exact star_nil _
  | cons y p' =>
    have hy : y = bSlash := by
      rcases authEnd_cases hend with h0 | ⟨x, r, he, hx | hx⟩
      · cases h0
      · rw [(List.cons.inj he).1, hx]
      · rcases pctAll_head hrun with h1 | h1
        · rw [(List.cons.inj he).1, hx] at h1
          exact absurd h1 (by decide)
        · rw [(List.cons.inj he).1, hx] at h1
          exact absurd h1 (by decide)
    subst hy
    rw [pctAll_cons_pos slash_pathChar] at hrun
    exact (pathAbempty_iff _).mpr (Or.inr ⟨p', rfl, hrun⟩)

theorem authEnd_of_abempty {p : Bytes} (hp : pathAbempty p) (q : Option Bytes) :
    isAuthEnd (p ++ queryTail q) = true := by
  rcases (pathAbempty_iff p).mp hp with rfl | ⟨r, rfl, _⟩
  · cases q <;> rfl
  · rfl

theorem str_slashes : str "//" = [bSlash, bSlash] := by decide

theorem render_absUri (sch : Bytes) (auth : Option Authority) (p : Bytes) (q : Option Bytes) :
    (AbsUri.mk sch auth p q).render =
      sch ++ bColon :: ((match auth with
        | some a => bSlash :: bSlash :: a.render
        | none => []) ++ (p ++ queryTail q)) := by
  cases auth <;> cases q <;> simp [AbsUri.render, queryTail, str_slashes]

/-- absolute-URI = scheme ":" hier-part [ "?" query ] (RFC 3986 4.3), with
hier-part = "//" authority path-abempty / path-absolute / path-rootless /
path-empty. The scheme ends at the first ":"; "//" after it starts an authority,
never a path. -/
def parseAbsUri (s : Bytes) : Option AbsUri :=
  match s with
  | [] => none
  | x :: r =>
    if isAlpha x then
      match r.dropWhile isSchemeChar with
      | [] => none
      | c :: r1 =>
        if c == bColon then
          match afterSlashes r1 with
          | some r2 =>
            match scanAuthority r2 with
            | some (a, r3) =>
              (scanPathQuery r3).map
                (fun pq => ⟨x :: r.takeWhile isSchemeChar, some a, pq.1, pq.2⟩)
            | none => none
          | none =>
            (scanPathQuery r1).map (fun pq => ⟨x :: r.takeWhile isSchemeChar, none, pq.1, pq.2⟩)
        else none
    else none

theorem parseAbsUri_sound {s : Bytes} {u : AbsUri} (h : parseAbsUri s = some u) :
    u.Valid ∧ u.render = s := by
  cases s with
  | nil => simp [parseAbsUri] at h
  | cons x r =>
    by_cases hx : isAlpha x = true
    · have er := List.takeWhile_append_dropWhile (p := isSchemeChar) (l := r)
      have hsch : scheme (x :: r.takeWhile isSchemeChar) :=
        (scheme_iff _).mpr ⟨x, _, rfl, hx, takeWhile_all _ _⟩
      cases hd : r.dropWhile isSchemeChar with
      | nil => simp [parseAbsUri, hx, hd] at h
      | cons c r1 =>
        rw [hd] at er
        by_cases hc : c = bColon
        · subst hc
          cases has : afterSlashes r1 with
          | some r2 =>
            have e1 := afterSlashes_eq_some has
            cases hau : scanAuthority r2 with
            | none => simp [parseAbsUri, hx, hd, has, hau] at h
            | some ar =>
              obtain ⟨a, r3⟩ := ar
              cases hpq : scanPathQuery r3 with
              | none => simp [parseAbsUri, hx, hd, has, hau, hpq] at h
              | some pq =>
                obtain ⟨p, q⟩ := pq
                simp only [parseAbsUri, hx, hd, has, hau, hpq, ite_true, beq_self_eq_true,
                  Option.map_some, Option.some.injEq] at h
                subst h
                obtain ⟨e2, hav, hend⟩ := scanAuthority_sound hau
                obtain ⟨e3, hp, hq⟩ := (scanPathQuery_iff _ _ _).mp hpq
                refine ⟨⟨hsch, ⟨hav, abempty_of_authEnd (q := q) (by rw [← e3]; exact hend) hp⟩,
                  hq⟩, ?_⟩
                rw [render_absUri]
                refine Eq.trans ?_ (congrArg (x :: ·) er)
                rw [e1, e2, e3]
                simp
          | none =>
            cases hpq : scanPathQuery r1 with
            | none => simp [parseAbsUri, hx, hd, has, hpq] at h
            | some pq =>
              obtain ⟨p, q⟩ := pq
              simp only [parseAbsUri, hx, hd, has, hpq, ite_true, beq_self_eq_true,
                Option.map_some, Option.some.injEq] at h
              subst h
              obtain ⟨e3, hp, hq⟩ := (scanPathQuery_iff _ _ _).mp hpq
              have hns : ∀ r', p ≠ bSlash :: bSlash :: r' := by
                intro r' hpe
                rw [e3, hpe] at has
                simp [afterSlashes] at has
              refine ⟨⟨hsch, (noAuthPath_iff p).mpr ⟨hp, hns⟩, hq⟩, ?_⟩
              rw [render_absUri]
              refine Eq.trans ?_ (congrArg (x :: ·) er)
              rw [e3]
              simp
        · have hc' : (c == bColon) = false := by simpa using hc
          simp [parseAbsUri, hx, hd, hc'] at h
    · simp [parseAbsUri, hx] at h

theorem parseAbsUri_complete {u : AbsUri} (hu : u.Valid) : parseAbsUri u.render = some u := by
  obtain ⟨sch, auth, p, q⟩ := u
  obtain ⟨hs, hpa, hq⟩ := hu
  obtain ⟨x, tl, rfl, hx, htl⟩ := (scheme_iff sch).mp hs
  rw [render_absUri]
  cases auth with
  | some a =>
    obtain ⟨hav, hpath⟩ := hpa
    have hsp := span_exact (p := isSchemeChar)
      (rest := bColon :: bSlash :: bSlash :: (a.render ++ (p ++ queryTail q)))
      (by intro y r hr; cases hr; decide) tl htl
    have hau := scanAuthority_complete (rest := p ++ queryTail q) hav (authEnd_of_abempty hpath q)
    have hpq := (scanPathQuery_iff (p ++ queryTail q) p q).mpr ⟨rfl, pathAbempty_run hpath, hq⟩
    show parseAbsUri (x :: (tl ++ bColon :: bSlash :: bSlash :: (a.render ++ (p ++ queryTail q)))) = _
    simp [parseAbsUri, hx, hsp.1, hsp.2, afterSlashes_cons, hau, hpq]
  | none =>
    have hpa' : pathAbsolute p ∨ pathRootless p ∨ p = [] := hpa
    obtain ⟨hrun, hns⟩ := (noAuthPath_iff p).mp hpa'
    have hsp := span_exact (p := isSchemeChar) (rest := bColon :: (p ++ queryTail q))
      (by intro y r hr; cases hr; decide) tl htl
    have has : afterSlashes (p ++ queryTail q) = none := by
      apply afterSlashes_none
      intro r he
      cases p with
      | nil =>
        cases q with
        | none => cases he
        | some w =>
          have := (List.cons.inj he).1
          revert this
          decide
      | cons y p' =>
        cases p' with
        | cons z p'' =>
          exact hns p'' (by rw [(List.cons.inj he).1, (List.cons.inj (List.cons.inj he).2).1])
        | nil =>
          cases q with
          | none => cases (List.cons.inj he).2
          | some w =>
            have := (List.cons.inj (List.cons.inj he).2).1
            revert this
            decide
    have hpq := (scanPathQuery_iff (p ++ queryTail q) p q).mpr ⟨rfl, hrun, hq⟩
    show parseAbsUri (x :: (tl ++ bColon :: ([] ++ (p ++ queryTail q)))) = _
    simp [parseAbsUri, hx, hsp.1, hsp.2, has, hpq]

theorem parseAbsUri_iff (s : Bytes) (u : AbsUri) :
    parseAbsUri s = some u ↔ u.Valid ∧ u.render = s :=
  ⟨parseAbsUri_sound, fun ⟨hv, he⟩ => he ▸ parseAbsUri_complete hv⟩

/-! ## request-target -/

def targetValidB : Target → Bool
  | .origin p q => absolutePathB p && q.all queryB
  | .absolute u => absUriValidB u
  | .authority h p => hostB h && portB p
  | .asterisk => true

theorem targetValidB_iff (t : Target) : targetValidB t = true ↔ t.Valid := by
  cases t with
  | origin p q =>
    simp only [targetValidB, Target.Valid, Bool.and_eq_true, absolutePathB_iff,
      option_all_iff queryB_iff]
  | absolute u => exact absUriValidB_iff u
  | authority h p =>
    simp only [targetValidB, Target.Valid, Bool.and_eq_true, hostB_iff, portB_iff]
  | asterisk => simp [targetValidB, Target.Valid]

/-- The request-target for a request with this method (RFC 9112 3.2): authority-form
only for CONNECT, asterisk-form only for OPTIONS. Otherwise a target that begins
with "/" is origin-form, and any other is absolute-form. -/
def parseTarget (method : Bytes) (s : Bytes) : Option Target :=
  if method == str "CONNECT" then
    match scanHostPort s with
    | some (h, some p, []) => some (.authority h p)
    | _ => none
  else
    match s with
    | [] => none
    | x :: r =>
      if x == bSlash then (scanPathQuery s).map (fun pq => .origin pq.1 pq.2)
      else if x == bStar && r.isEmpty then
        if method == str "OPTIONS" then some .asterisk else none
      else (parseAbsUri s).map .absolute

end Http1Spec.Ref
