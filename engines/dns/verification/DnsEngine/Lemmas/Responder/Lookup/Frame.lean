import DnsEngine.Lemmas.Responder.AnswerAll
import DnsEngine.Lemmas.Responder.Store

/-! # What the zone lookup may change

`Server::follow`, the zone lookup of `resolve.rs`, writes only the stage and
sections arenas, in place, never below the octets the reply has staged; it
keeps the question's name at the stage's front and what the reply says of
the question (`qname_len`, the echo, QTYPE, QCLASS) and of OPT. Every name it
goes on to follow, or hands back as `Missing`, lies inside the stage.

* `Keeps`: the server with only the stage and sections arenas rewritten, of
  the same lengths, the stage's first `k` octets kept.
* `Moves`: `Keeps` for a reply that keeps its question and OPT and stages at
  least `k` octets.
* `follow_moves`: what `Server::follow` keeps. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderLookupFrame

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

theorem bind_eq_ok {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

/-- The server `s'` is `s` with only the stage and sections arenas rewritten,
each of the same length, the stage's first `k` octets kept. -/
def Keeps (MI : responder.Memory M Z R B O S X) (k : Nat) (s s' : responder.Server M Z R B O S X) :
    Prop :=
  ∃ t t2, s' = { s with arenas := { s.arenas with stage := t, sections := t2 } } ∧
    (∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length ∧
        st'.val.take k = st.val.take k) ∧
    (∀ rs, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rs →
      ∃ rs', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok rs' ∧
        rs'.length = rs.length)

theorem Keeps.refl (MI : responder.Memory M Z R B O S X) (k : Nat) (s : responder.Server M Z R B O S X) :
    Keeps MI k s s :=
  ⟨s.arenas.stage, s.arenas.sections, rfl, fun st h => ⟨st, h, rfl, rfl⟩, fun rs h => ⟨rs, h, rfl⟩⟩

theorem Keeps.trans {MI : responder.Memory M Z R B O S X} {k : Nat} {s s1 s2 : responder.Server M Z R B O S X}
    (h1 : Keeps MI k s s1) (h2 : Keeps MI k s1 s2) : Keeps MI k s s2 := by
  obtain ⟨t, t2, rfl, hst, hsec⟩ := h1
  obtain ⟨u, u2, rfl, hst', hsec'⟩ := h2
  refine ⟨u, u2, rfl, fun st h => ?_, fun rs h => ?_⟩
  · obtain ⟨st', h', hl, ht⟩ := hst st h
    obtain ⟨st'', h'', hl', ht'⟩ := hst' st' h'
    exact ⟨st'', h'', hl'.trans hl, ht'.trans ht⟩
  · obtain ⟨rs', h', hl⟩ := hsec rs h
    obtain ⟨rs'', h'', hl'⟩ := hsec' rs' h'
    exact ⟨rs'', h'', hl'.trans hl⟩

theorem Keeps.mono {MI : responder.Memory M Z R B O S X} {k k' : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') (hk : k' ≤ k) : Keeps MI k' s s' := by
  obtain ⟨t, t2, rfl, hst, hsec⟩ := h
  refine ⟨t, t2, rfl, fun st hs => ?_, hsec⟩
  obtain ⟨st', h', hl, ht⟩ := hst st hs
  refine ⟨st', h', hl, ?_⟩
  have := congrArg (List.take k') ht
  simpa [List.take_take, Nat.min_eq_left hk] using this

theorem Keeps.frame {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') : DnsResponderBare.Frame MI s s' := by
  obtain ⟨t, t2, rfl, hst, hsec⟩ := h
  exact ⟨t, t2, s.scratch, rfl, fun st h => by obtain ⟨st', h', hl, -⟩ := hst st h; exact ⟨st', h', hl⟩, hsec⟩

/-- The stage's length, kept by `Keeps`. -/
theorem Keeps.stage {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) :
    ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s'.arenas.stage = ok st' ∧
      st'.length = st.length ∧ st'.val.take k = st.val.take k := by
  obtain ⟨t, t2, rfl, hs, -⟩ := h
  exact hs st hst

/-- The sections arena has a row more than the reply's records but the OPT
row: `push` keeps one row for OPT whether the reply has it or not, so with no
OPT every count stays below the arena's length. -/
def Room (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) : Prop :=
  ∃ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows ∧
    rp.answers.val + rp.authorities.val + rp.glue.val + rp.extra.val + 1 ≤ rows.length

/-- `Room` across `Keeps`, with no more records. -/
theorem Keeps.room {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') {rp rp' : responder.write.Reply}
    (hc : rp'.answers.val + rp'.authorities.val + rp'.glue.val + rp'.extra.val ≤
      rp.answers.val + rp.authorities.val + rp.glue.val + rp.extra.val) :
    Room MI s rp → Room MI s' rp' := by
  rintro ⟨rows, hr, hl⟩
  obtain ⟨t, t2, rfl, -, hsec⟩ := h
  obtain ⟨rs', h', hl'⟩ := hsec rows hr
  exact ⟨rs', h', by omega⟩

/-- What one step of the lookup keeps: the server's arenas but the stage and
sections, the stage's first `k` octets, the reply's question and OPT, at
least `k` octets staged, and the sections arena's room (`Room`). -/
structure Moves (MI : responder.Memory M Z R B O S X) (k : Nat) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) :
    Prop where
  keeps : Keeps MI k s s'
  staged : k ≤ rp'.staged.val
  qname_len : rp'.qname_len = rp.qname_len
  echo : rp'.echo = rp.echo
  qtype : rp'.qtype = rp.qtype
  qclass : rp'.qclass = rp.qclass
  opt : rp'.opt = rp.opt
  room : Room MI s rp → Room MI s' rp'

theorem Moves.refl (MI : responder.Memory M Z R B O S X) {k : Nat} (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (hk : k ≤ rp.staged.val) : Moves MI k s rp s rp :=
  ⟨Keeps.refl MI k s, hk, rfl, rfl, rfl, rfl, rfl, id⟩

theorem Moves.trans {MI : responder.Memory M Z R B O S X} {k : Nat} {s s1 s2 : responder.Server M Z R B O S X}
    {rp rp1 rp2 : responder.write.Reply} (h1 : Moves MI k s rp s1 rp1) (h2 : Moves MI k s1 rp1 s2 rp2) :
    Moves MI k s rp s2 rp2 :=
  ⟨h1.keeps.trans h2.keeps, h2.staged, h2.qname_len.trans h1.qname_len, h2.echo.trans h1.echo,
    h2.qtype.trans h1.qtype, h2.qclass.trans h1.qclass, h2.opt.trans h1.opt, fun h => h2.room (h1.room h)⟩

/-! ## The stage and the sections -/

theorem copied_take (x out : List U8) (fr dst i k : Nat) (hk : k ≤ dst) (hd : dst ≤ out.length) :
    (DnsResponderEcho.copied x out fr dst i).take k = out.take k := by
  unfold DnsResponderEcho.copied
  rw [List.append_assoc, List.take_append_of_le_length (by simp; omega)]
  simp [List.take_take, Nat.min_eq_left hk]

theorem slice_len_le (x : Slice U8) : x.length ≤ Usize.max := by
  have := x.property; simp only [Slice.length]; omega

/-- `stage` appends `len` octets at the octets staged, or changes nothing. -/
theorem stage_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (x : Slice U8) (fr len : Usize)
    (k : Nat) (hk : k ≤ rp.staged.val) (st : Slice U8)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage MI s rp x fr len = ok (o, s', rp')) :
    Moves MI k s rp s' rp' ∧ (∀ a, o = some a → a = rp.staged ∧ rp'.staged.val = a.val + len.val ∧
      a.val + len.val ≤ st.length) ∧ (o = none → rp' = rp) := by
  obtain ⟨out, back, hm, hr, hback⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  rw [hst, ok.injEq] at hr; subst hr
  obtain ⟨b, out1, hc, hiff, hb1, hb0⟩ := DnsResponderEcho.copy_spec x st fr len rp.staged
    (slice_len_le st) (slice_len_le x)
  unfold responder.write.Server.stage at h
  obtain ⟨⟨a1, a2⟩, hm1, h⟩ := bind_eq_ok h
  rw [hm, ok.injEq, Prod.mk.injEq] at hm1
  obtain ⟨rfl, rfl⟩ := hm1
  obtain ⟨⟨b, out1⟩, hc1, h⟩ := bind_eq_ok h
  rw [hc, ok.injEq, Prod.mk.injEq] at hc1
  obtain ⟨rfl, rfl⟩ := hc1
  have hl1 : out1.length = st.length := by
    cases b
    · rw [hb0 rfl]
    · simp only [Slice.length]; rw [hb1 rfl]
      exact DnsResponderEcho.copied_length _ _ _ _ _ (by have := (hiff.mp rfl).1; simpa [Slice.length] using this)
        (by have := (hiff.mp rfl).2; simpa [Slice.length] using this)
  have hkeep : Keeps MI k s { s with arenas := { s.arenas with stage := back out1 } } := by
    refine ⟨back out1, s.arenas.sections, rfl, fun st' h' => ?_, fun rs h => ⟨rs, h, rfl⟩⟩
    rw [hst, ok.injEq] at h'; subst h'
    refine ⟨out1, hback out1 hl1, hl1, ?_⟩
    cases b
    · rw [hb0 rfl]
    · rw [hb1 rfl]; exact copied_take _ _ _ _ _ _ hk (by have := (hiff.mp rfl).2; simp [Slice.length] at this; omega)
  cases b
  · simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨⟨hkeep, hk, rfl, rfl, rfl, rfl, rfl, hkeep.room (le_refl _)⟩, ?_, fun _ => rfl⟩
    intro a ha; cases ha
  · have hfit := hiff.mp rfl
    simp only [uncurry_apply_pair, ↓reduceIte] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    have hiv := DnsResponderStore.add_val hi
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨⟨hkeep, by show k ≤ i.val; omega, rfl, rfl, rfl, rfl, rfl, hkeep.room (le_refl _)⟩, ?_, ?_⟩
    rotate_left
    · intro ha; cases ha
    intro a ha
    cases ha
    exact ⟨rfl, hiv, hfit.2⟩


/-- The stage of `s` is `L` octets long. -/
def StageLen (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (L : Nat) : Prop :=
  ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → st.length = L

theorem Keeps.stageLen {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') {L : Nat} (hL : StageLen MI s L) (hlaw : DnsResponderArena.MemoryLawful MI) :
    StageLen MI s' L := by
  obtain ⟨st, -, -, hst, -⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  obtain ⟨st', h', hl, -⟩ := h.stage hst
  intro x hx
  rw [h', ok.injEq] at hx; subst hx
  rw [hl, hL st hst]

theorem Keeps.records_len {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') : s'.records_len = s.records_len := by
  obtain ⟨t, t2, rfl, -, -⟩ := h; rfl

theorem Keeps.record {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') (i : Usize) :
    responder.store.Server.record MI s' i = responder.store.Server.record MI s i := by
  obtain ⟨t, t2, rfl, -, -⟩ := h; rfl

theorem from_residual_err {T : Type} {r : core.result.Result Never responder.resolve.Full}
    {r1 : core.result.Result T responder.resolve.Full}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame responder.resolve.Full) r = ok r1) : ∃ e, r1 = .Err e := by
  cases r with
  | Ok x => cases x
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at h
    exact ⟨e, h.symm⟩

theorem branch_cont {T : Type} {r : core.result.Result T responder.resolve.Full} {v : T}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : r = .Ok v := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch] at h ⊢; exact h

theorem update_ok {α : Type} {v : Slice α} {i : Usize} {x : α} {nv : Slice α}
    (h : v.update i x = ok nv) : i.val < v.length ∧ nv = v.set i x := by
  unfold Slice.update at h
  split at h
  · simp at h
  · rename_i y hy
    rw [ok.injEq] at h
    refine ⟨?_, by rw [← h]; rfl⟩
    have := List.getElem?_eq_some_iff.mp hy
    simp only [Slice.length]; exact this.1

/-- What a step's result says of the stage: a name it goes on to follow, or
hands back as missing, lies inside the stage's `L` octets. -/
def StepIn (L : Nat) (r : core.result.Result responder.resolve.Step responder.resolve.Full) : Prop :=
  ∀ a l, (r = .Ok (.Next a l) ∨ r = .Ok (.Missing a l)) → a.val + l.val ≤ L ∧ l.val ≤ 65535

/-- Every zone row's RDATA is at most 65,535 octets (RDLENGTH, RFC 1035
4.1.3). -/
def RowsShort (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) : Prop :=
  ∀ i row, i.val < s.records_len.val → responder.store.Server.record MI s i = ok row →
    row.data_len.val ≤ 65535

theorem Keeps.rowsShort {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') (hr : RowsShort MI s) : RowsShort MI s' := by
  intro i row hi hrow; rw [h.record] at hrow; rw [h.records_len] at hi; exact hr i row hi hrow

theorem stepIn_err (L : Nat) (e : responder.resolve.Full) : StepIn L (.Err e) := by
  intro a l h; rcases h with h | h <;> cases h

theorem stepIn_done (L : Nat) : StepIn L (.Ok .Done) := by
  intro a l h; rcases h with h | h <;> cases h

theorem stepIn_res {L : Nat} {r : core.result.Result Never responder.resolve.Full}
    {r1 : core.result.Result responder.resolve.Step responder.resolve.Full}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _
      (core.convert.FromSame responder.resolve.Full) r = ok r1) : StepIn L r1 := by
  obtain ⟨e, rfl⟩ := from_residual_err h; exact stepIn_err L e

theorem stage_len_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (x : Slice U8) (fr len : Usize)
    (k : Nat) (hk : k ≤ rp.staged.val) (L : Nat) (hL : StageLen MI s L)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage MI s rp x fr len = ok (o, s', rp')) :
    Moves MI k s rp s' rp' ∧ (∀ a, o = some a → a = rp.staged ∧ rp'.staged.val = a.val + len.val ∧
      a.val + len.val ≤ L) ∧ (o = none → rp' = rp) := by
  obtain ⟨st, -, -, hst, -⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  have := stage_moves MI hlaw s rp x fr len k hk st hst h
  rw [hL st hst] at this; exact this

/-- `stage_octets` appends `len` octets of the octets arena at the octets
staged, or changes nothing. -/
theorem stage_octets_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (fr len : Usize)
    (k : Nat) (hk : k ≤ rp.staged.val) (L : Nat) (hL : StageLen MI s L)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage_octets MI s rp fr len = ok (o, s', rp')) :
    Moves MI k s rp s' rp' ∧ (∀ a, o = some a → a = rp.staged ∧ rp'.staged.val = a.val + len.val ∧
      a.val + len.val ≤ L) ∧ (o = none → rp' = rp) := by
  unfold responder.write.Server.stage_octets at h
  obtain ⟨x, hx, h⟩ := bind_eq_ok h
  have h' : responder.write.Server.stage MI s rp x fr len = ok (o, s', rp') := by
    unfold responder.write.Server.stage; exact h
  exact stage_len_moves MI hlaw s rp x fr len k hk L hL h'

theorem stage_again_loop_keeps (fr len at_ : Usize) :
    ∀ n (out : Slice U8) (i : Usize) out', len.val - i.val ≤ n →
      responder.write.Server.stage_again_loop fr len at_ out i = ok out' →
      out'.length = out.length ∧ out'.val.take at_.val = out.val.take at_.val := by
  intro n
  induction n with
  | zero =>
    intro out i out' hn h
    rw [responder.write.Server.stage_again_loop] at h
    have : ¬ i < len := by scalar_tac
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro out i out' hn h
    rw [responder.write.Server.stage_again_loop] at h
    split at h
    · obtain ⟨i1, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
      have hi3v := DnsResponderStore.add_val hi3
      have hi4v := DnsResponderStore.add_val hi4
      obtain ⟨-, hsl⟩ := update_ok hs1
      obtain ⟨hl, ht⟩ := ih s1 i4 out' (by simp at hi4v; omega) h
      subst hsl
      refine ⟨by rw [hl]; simp, ?_⟩
      rw [ht]
      simp only [Slice.set_val_eq]
      rw [List.take_set_of_le (by omega)]
    · rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩

/-- `stage_again` appends `len` octets of the stage from `fr` at the octets
staged, or changes nothing. -/
theorem stage_again_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (fr len : Usize)
    (k : Nat) (hk : k ≤ rp.staged.val) (L : Nat) (hL : StageLen MI s L)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage_again MI s rp fr len = ok (o, s', rp')) :
    Moves MI k s rp s' rp' ∧ (∀ a, o = some a → a = rp.staged ∧ rp'.staged.val = a.val + len.val ∧
      a.val + len.val ≤ L) ∧ (o = none → rp' = rp) := by
  obtain ⟨out, back, hm, hr, hback⟩ := hlaw.2.2.2.2.1 s.arenas.stage
  have hLo := hL out hr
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
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨⟨⟨back out, s.arenas.sections, rfl, fun st h' => ?_, fun rs h => ⟨rs, h, rfl⟩⟩, hk,
      rfl, rfl, rfl, rfl, rfl, id⟩, (fun a ha => by cases ha), fun _ => rfl⟩
    rw [hr, ok.injEq] at h'; subst h'
    exact ⟨out, hback out rfl, rfl, rfl⟩
  · rename_i hg
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hg
    obtain ⟨⟨⟨hg1, hg2⟩, hg3⟩, hg4⟩ := hg
    obtain ⟨out1, hl, h⟩ := bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    have hi4v := DnsResponderStore.add_val hi4
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨hl1, ht1⟩ := stage_again_loop_keeps fr len rp.staged (len.val) out 0#usize out1 (by simp) hl
    refine ⟨⟨⟨back out1, s.arenas.sections, rfl, fun st h' => ?_, fun rs h => ⟨rs, h, rfl⟩⟩,
      by show k ≤ i4.val; omega, rfl, rfl, rfl, rfl, rfl, id⟩, (fun a ha => ?_), (fun ha => by cases ha)⟩
    · rw [hr, ok.injEq] at h'; subst h'
      refine ⟨out1, hback out1 hl1, hl1, ?_⟩
      have := congrArg (List.take k) ht1
      simpa [List.take_take, Nat.min_eq_left hk] using this
    · cases ha
      refine ⟨rfl, hi4v, ?_⟩
      have : out.length = Slice.len out := by simp [Slice.length]
      scalar_tac


/-- `put` rewrites one row of the sections arena, or nothing. -/
theorem put_keeps (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (n : Usize) (rec : fictionet_proto_dns.dns_message.Record) (k : Nat)
    {b : Bool} {s' : responder.Server M Z R B O S X}
    (h : responder.write.Server.put MI s n rec = ok (b, s')) : Keeps MI k s s' := by
  obtain ⟨rows, back, hm, hr, hback⟩ := hlaw.2.2.2.2.2 s.arenas.sections
  unfold responder.write.Server.put at h
  obtain ⟨⟨a1, a2⟩, hm1, h⟩ := bind_eq_ok h
  rw [hm, ok.injEq, Prod.mk.injEq] at hm1
  obtain ⟨rfl, rfl⟩ := hm1
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s.arenas.stage, back rows, rfl, fun st h => ⟨st, h, rfl, rfl⟩,
      fun rs h => by rw [hr, ok.injEq] at h; subst h; exact ⟨rows, hback rows rfl, rfl⟩⟩
  · obtain ⟨rows1, hu, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := update_ok hu
    rw [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s.arenas.stage, back (rows.set n rec), rfl, fun st h => ⟨st, h, rfl, rfl⟩,
      fun rs h => by
        rw [hr, ok.injEq] at h; subst h
        exact ⟨rows.set n rec, hback _ (by simp [Slice.set, Slice.setAtNat, Slice.length]),
          by simp [Slice.set, Slice.setAtNat, Slice.length]⟩⟩

theorem Moves.of_keeps {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} (h : Keeps MI k s s') (hk : k ≤ rp'.staged.val)
    (h1 : rp'.qname_len = rp.qname_len) (h2 : rp'.echo = rp.echo) (h3 : rp'.qtype = rp.qtype)
    (h4 : rp'.qclass = rp.qclass) (h5 : rp'.opt = rp.opt) (h6 : Room MI s rp → Room MI s' rp') :
    Moves MI k s rp s' rp' :=
  ⟨h, hk, h1, h2, h3, h4, h5, h6⟩

/-- `push` puts one row in a section, or nothing. -/
theorem push_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (part : responder.resolve.Part)
    (rec : fictionet_proto_dns.dns_message.Record) (k : Nat) (hk : k ≤ rp.staged.val)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.push MI s rp part rec = ok (r, s', rp')) : Moves MI k s rp s' rp' := by
  unfold responder.resolve.Server.push at h
  obtain ⟨opt, hopt, h⟩ := bind_eq_ok h
  obtain ⟨sec, hsec, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Moves.refl MI s rp hk
  · rename_i hroom
    -- the guard: the records, one more, and the OPT row's place fit
    have hroom' : i3.val ≤ sec.length := by
      simp only [gt_iff_lt, UScalar.lt_equiv, Slice.len_val, not_lt] at hroom; exact hroom
    have hov : opt.val ≤ 1 ∧ (rp.opt = true → opt.val = 1) ∧ (rp.opt = false → opt.val = 0) := by
      split at hopt <;> rename_i ho <;> simp only [ok.injEq] at hopt <;> subst hopt <;> simp [ho]
    have hiv : i.val = rp.answers.val + rp.authorities.val + opt.val + rp.glue.val + rp.extra.val := by
      unfold responder.write.Reply.records at hi
      obtain ⟨a, ha, hi⟩ := bind_eq_ok hi
      obtain ⟨c, hc, hi⟩ := bind_eq_ok hi
      unfold responder.write.Reply.additional at hc
      obtain ⟨o, ho, hc⟩ := bind_eq_ok hc
      obtain ⟨b, hb, hc⟩ := bind_eq_ok hc
      have hoo : o.val = opt.val := by
        split at ho <;> rename_i hx <;> simp only [ok.injEq] at ho <;> subst ho <;>
          [exact (hov.2.1 hx).symm; exact (hov.2.2 (by simpa using hx)).symm]
      have := DnsResponderStore.add_val ha
      have := DnsResponderStore.add_val hb
      have := DnsResponderStore.add_val hc
      have := DnsResponderStore.add_val hi
      omega
    have hi1v := DnsResponderStore.add_val hi1
    have hi2v := DnsResponderStore.sub_val hi2
    have hi3v := DnsResponderStore.add_val hi3
    have h1 : (1#usize : Usize).val = 1 := rfl
    have hfit : rp.answers.val + rp.authorities.val + rp.glue.val + rp.extra.val + 2 ≤ sec.length := by
      omega
    obtain ⟨n, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, s1⟩, hput, h⟩ := bind_eq_ok h
    have hkp := put_keeps MI hlaw s n rec k hput
    have hroom1 : ∀ rp1 : responder.write.Reply,
        rp1.answers.val + rp1.authorities.val + rp1.glue.val + rp1.extra.val ≤
          rp.answers.val + rp.authorities.val + rp.glue.val + rp.extra.val + 1 →
        Room MI s rp → Room MI s1 rp1 := by
      intro rp1 hc _
      obtain ⟨t, t2, he, -, hs2⟩ := hkp
      obtain ⟨rs', h', hl'⟩ := hs2 sec hsec
      exact ⟨rs', by rw [he]; exact h', by omega⟩
    simp only [uncurry_apply_pair] at h
    split at h
    · split at h <;>
      · obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
        have := DnsResponderStore.add_val hi4
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact Moves.of_keeps hkp hk rfl rfl rfl rfl rfl (hroom1 _ (by simp only; omega))
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact Moves.of_keeps hkp hk rfl rfl rfl rfl rfl (hroom1 _ (by omega))

/-- `add` stages one zone row and puts it in a section, or ends with `Full`;
the RDATA it stages lies inside the stage. -/
theorem add_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (part : responder.resolve.Part)
    (i : Usize) (owner : responder.resolve.Owner) (k : Nat) (hk : k ≤ rp.staged.val) (L : Nat)
    (hL : StageLen MI s L)
    {r : core.result.Result Usize responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.add MI s rp part i owner = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ ∀ row, responder.store.Server.record MI s i = ok row →
      ∀ d, r = .Ok d → d.val + row.data_len.val ≤ L := by
  unfold responder.resolve.Server.add at h
  obtain ⟨row, hrow, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨⟨o, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨hm1, ho1, hn1⟩ := stage_octets_moves MI hlaw s rp row.owner row.owner_len k hk L hL h1
    have hL1 := hm1.keeps.stageLen hL hlaw
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hm1, fun _ _ d hd => by cases hd⟩
    · obtain ⟨i1, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
      obtain ⟨hm2, ho2, hn2⟩ := stage_octets_moves MI hlaw s1 rp1 row.data row.data_len k hm1.staged L hL1 h2
      simp only [uncurry_apply_pair] at h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1.trans hm2, fun _ _ d hd => by cases hd⟩
      · rename_i data
        obtain ⟨i2, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨r3, s3, rp3⟩, h3, h⟩ := bind_eq_ok h
        have hm3 := push_moves MI hlaw s2 rp2 part _ k hm2.staged h3
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, -, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨(hm1.trans hm2).trans hm3, fun row' hrow' d hd => ?_⟩
          rw [hrow, ok.injEq] at hrow'; subst hrow'
          cases hd
          exact (ho2 data rfl).2.2
        · obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
          obtain ⟨e, rfl⟩ := from_residual_err hr1
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨(hm1.trans hm2).trans hm3, fun _ _ d hd => by cases hd⟩
  · obtain ⟨i1, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨hm2, ho2, hn2⟩ := stage_octets_moves MI hlaw s rp row.data row.data_len k hk L hL h2
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hm2, fun _ _ d hd => by cases hd⟩
    · rename_i data
      obtain ⟨i2, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨r3, s3, rp3⟩, h3, h⟩ := bind_eq_ok h
      have hm3 := push_moves MI hlaw s2 rp2 part _ k hm2.staged h3
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, -, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨hm2.trans hm3, fun row' hrow' d hd => ?_⟩
        rw [hrow, ok.injEq] at hrow'; subst hrow'
        cases hd
        exact (ho2 data rfl).2.2
      · obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
        obtain ⟨e, rfl⟩ := from_residual_err hr1
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm2.trans hm3, fun _ _ d hd => by cases hd⟩

/-- `negative` stages the zone's SOA in the authority section and sets its
TTL, or ends with `Full`. -/
theorem negative_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z : Usize) (rcode : U16)
    (k : Nat) (hk : k ≤ rp.staged.val) (L : Nat) (hL : StageLen MI s L)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s rp z rcode = ok (r, s', rp')) : Moves MI k s rp s' rp' := by
  unfold responder.resolve.Server.negative at h
  obtain ⟨zr, -, h⟩ := bind_eq_ok h
  obtain ⟨row, -, h⟩ := bind_eq_ok h
  obtain ⟨oc, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨mn, -, h⟩ := bind_eq_ok h
  obtain ⟨cl, -, h⟩ := bind_eq_ok h
  obtain ⟨ttl, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  obtain ⟨hm1, -⟩ := add_moves MI hlaw s { rp with rcode := rcode } _ _ _ k hk L hL h1
  have hm1' : Moves MI k s rp s1 rp1 :=
    ⟨hm1.keeps, hm1.staged, hm1.qname_len, hm1.echo, hm1.qtype, hm1.qclass, hm1.opt, hm1.room⟩
  simp only [uncurry_apply_pair] at h
  obtain ⟨cf, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨i2, -, h⟩ := bind_eq_ok h
    obtain ⟨n, -, h⟩ := bind_eq_ok h
    obtain ⟨r2, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, s2⟩, hp, h⟩ := bind_eq_ok h
    have hk2 := put_keeps MI hlaw s1 n _ k hp
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hm1'.trans (Moves.of_keeps hk2 hm1'.staged rfl rfl rfl rfl rfl (hk2.room (le_refl _)))
  · obtain ⟨r2, -, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hm1'


theorem add_one_val {i j : Usize} (h : i + 1#usize = ok j) : j.val = i.val + 1 := by
  have := DnsResponderStore.add_val h; simpa using this

theorem lt_false {a b : Usize} (h : b.val ≤ a.val) : ¬ a < b := by scalar_tac

/-- `addresses_of` adds address rows, or ends with `Full`. -/
theorem addresses_of_loop_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (t : Usize) (six : Bool) (cls : U16) (part : responder.resolve.Part) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → k ≤ rp.staged.val → StageLen MI s L →
      responder.resolve.Server.addresses_of_loop MI s rp t six cls part i = ok (r, s', rp') →
      Moves MI k s rp s' rp' := by
  intro n
  induction n with
  | zero =>
    intro s rp i r s' rp' hn hk hL h
    rw [responder.resolve.Server.addresses_of_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Moves.refl MI s rp hk
  | succ n ih =>
    intro s rp i r s' rp' hn hk hL h
    rw [responder.resolve.Server.addresses_of_loop] at h
    split at h
    · obtain ⟨row, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨b1, -, h⟩ := bind_eq_ok h
          obtain ⟨b2, -, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨hm1, -⟩ := add_moves MI hlaw s rp part i _ k hk L hL h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, -, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              exact hm1.trans (ih s1 rp1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) hm1.staged
                (hm1.keeps.stageLen hL hlaw) h)
            · obtain ⟨r2, -, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact hm1
          · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            exact ih s rp i1 r s' rp' (by omega) hk hL h
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp i1 r s' rp' (by omega) hk hL h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp i1 r s' rp' (by omega) hk hL h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact Moves.refl MI s rp hk

theorem addresses_of_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (t : Usize) (six : Bool)
    (cls : U16) (glue : Bool) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    Moves MI k s rp s' rp' := by
  unfold responder.resolve.Server.addresses_of at h
  obtain ⟨part, -, h⟩ := bind_eq_ok h
  exact addresses_of_loop_moves MI hlaw k L t six cls part _ s rp 0#usize r s' rp' le_rfl hk hL h

/-- `addresses` adds the addresses of the targets of rows `n` to `upto`. -/
theorem addresses_loop_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (upto : Usize) (pick : responder.resolve.Pick) :
    ∀ m (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (n : Usize) r s' rp',
      upto.val - n.val ≤ m → k ≤ rp.staged.val → StageLen MI s L →
      responder.resolve.Server.addresses_loop MI s rp upto pick n = ok (r, s', rp') →
      Moves MI k s rp s' rp' := by
  intro m
  induction m with
  | zero =>
    intro s rp n r s' rp' hn hk hL h
    rw [responder.resolve.Server.addresses_loop.eq_def] at h
    simp only [lt_false (by omega : upto.val ≤ n.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Moves.refl MI s rp hk
  | succ m ih =>
    intro s rp n r s' rp' hn hk hL h
    rw [responder.resolve.Server.addresses_loop.eq_def] at h
    split at h
    · obtain ⟨row, -, h⟩ := bind_eq_ok h
      obtain ⟨st, -, h⟩ := bind_eq_ok h
      obtain ⟨o, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        have := add_one_val hn1
        exact ih s rp n1 r s' rp' (by omega) hk hL h
      · obtain ⟨b, -, h⟩ := bind_eq_ok h
        obtain ⟨taken, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨glue, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          have hm1 := addresses_of_moves MI hlaw k L s rp _ _ _ glue hk hL h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, -, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
            have := add_one_val hn1
            exact hm1.trans (ih s1 rp1 n1 r s' rp' (by omega) hm1.staged (hm1.keeps.stageLen hL hlaw) h)
          · obtain ⟨r2, -, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact hm1
        · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
          have := add_one_val hn1
          exact ih s rp n1 r s' rp' (by omega) hk hL h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact Moves.refl MI s rp hk

theorem addresses_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (fr upto : Usize)
    (pick : responder.resolve.Pick) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {r s' rp'}
    (h : responder.resolve.Server.addresses MI s rp fr upto pick = ok (r, s', rp')) :
    Moves MI k s rp s' rp' :=
  addresses_loop_moves MI hlaw k L upto pick _ s rp fr r s' rp' le_rfl hk hL h

theorem additional_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {r s' rp'}
    (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) : Moves MI k s rp s' rp' := by
  unfold responder.resolve.Server.additional at h
  exact addresses_moves MI hlaw k L s rp _ _ _ hk hL h

/-- `referral` puts the cut's NS rows in the authority section and their
addresses in the additional section. -/
theorem referral_loop_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (z owner : Usize) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → k ≤ rp.staged.val → StageLen MI s L →
      responder.resolve.Server.referral_loop MI s rp z owner i = ok (r, s', rp') →
      Moves MI k s rp s' rp' := by
  intro n
  induction n with
  | zero =>
    intro s rp i r s' rp' hn hk hL h
    rw [responder.resolve.Server.referral_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    obtain ⟨upto, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    have hm1 := addresses_moves MI hlaw k L s rp _ _ _ hk hL h1
    simp only [uncurry_apply_pair] at h
    obtain ⟨cf, -, h⟩ := bind_eq_ok h
    split at h
    · exact hm1.trans (addresses_moves MI hlaw k L s1 rp1 _ _ _ hm1.staged (hm1.keeps.stageLen hL hlaw) h)
    · obtain ⟨r2, -, h⟩ := bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hm1
  | succ n ih =>
    intro s rp i r s' rp' hn hk hL h
    rw [responder.resolve.Server.referral_loop] at h
    split at h
    · obtain ⟨row, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hm1, -⟩ := add_moves MI hlaw s rp _ i _ k hk L hL h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, -, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            exact hm1.trans (ih s1 rp1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) hm1.staged
              (hm1.keeps.stageLen hL hlaw) h)
          · obtain ⟨r2, -, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact hm1
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp i1 r s' rp' (by omega) hk hL h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp i1 r s' rp' (by omega) hk hL h
    · obtain ⟨upto, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hm1 := addresses_moves MI hlaw k L s rp _ _ _ hk hL h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, -, h⟩ := bind_eq_ok h
      split at h
      · exact hm1.trans (addresses_moves MI hlaw k L s1 rp1 _ _ _ hm1.staged (hm1.keeps.stageLen hL hlaw) h)
      · obtain ⟨r2, -, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hm1

theorem referral_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z cut : Usize)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {r s' rp'}
    (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) : Moves MI k s rp s' rp' := by
  unfold responder.resolve.Server.referral at h
  obtain ⟨rr, -, h⟩ := bind_eq_ok h
  have := referral_loop_moves MI hlaw k L z rr.owner _ s { rp with rcode := responder.write.NOERROR }
    0#usize r s' rp' le_rfl hk hL h
  exact ⟨this.keeps, this.staged, this.qname_len, this.echo, this.qtype, this.qclass, this.opt, this.room⟩


/-- `add_once` adds a zone row to the answer unless it is there. -/
theorem add_once_loop_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (d : Usize)
    (row : responder.RecordRow) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) :
    ∀ m (n : Usize) r s' rp', rp.answers.val - n.val ≤ m →
      responder.resolve.Server.add_once_loop MI s rp d row n = ok (r, s', rp') → Moves MI k s rp s' rp' := by
  intro m
  induction m with
  | zero =>
    intro n r s' rp' hn h
    rw [responder.resolve.Server.add_once_loop] at h
    simp only [lt_false (by omega : rp.answers.val ≤ n.val), ↓reduceIte] at h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨hm1, -⟩ := add_moves MI hlaw s rp _ d _ k hk L hL h1
    simp only [uncurry_apply_pair] at h
    obtain ⟨cf, -, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hm1
    · obtain ⟨r2, -, h⟩ := bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hm1
  | succ m ih =>
    intro n r s' rp' hn h
    rw [responder.resolve.Server.add_once_loop] at h
    split at h
    · obtain ⟨r1, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact Moves.refl MI s rp hk
      · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        have := add_one_val hn1
        exact ih n1 r s' rp' (by omega) h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨hm1, -⟩ := add_moves MI hlaw s rp _ d _ k hk L hL h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, -, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hm1
      · obtain ⟨r2, -, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hm1

theorem add_once_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (d : Usize)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {r s' rp'}
    (h : responder.resolve.Server.add_once MI s rp d = ok (r, s', rp')) : Moves MI k s rp s' rp' := by
  unfold responder.resolve.Server.add_once at h
  obtain ⟨row, -, h⟩ := bind_eq_ok h
  exact add_once_loop_moves MI hlaw k L s rp d row hk hL _ 0#usize r s' rp' le_rfl h

/-- `dname`: the DNAME, the CNAME made from it and the name it leads to,
staged inside the stage; or YXDOMAIN, or `Full`. -/
theorem dname_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (d at_ len : Usize)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {r s' rp'}
    (h : responder.resolve.Server.dname MI s rp d at_ len = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  unfold responder.resolve.Server.dname at h
  obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  have hm1 := add_once_moves MI hlaw k L s rp d hk hL h1
  have hL1 := hm1.keeps.stageLen hL hlaw
  simp only [uncurry_apply_pair] at h
  obtain ⟨cf, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨row, -, h⟩ := bind_eq_ok h
    obtain ⟨st, -, h⟩ := bind_eq_ok h
    obtain ⟨oc, -, h⟩ := bind_eq_ok h
    obtain ⟨above, -, h⟩ := bind_eq_ok h
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    obtain ⟨i1, -, h⟩ := bind_eq_ok h
    obtain ⟨i2, -, h⟩ := bind_eq_ok h
    obtain ⟨pre, -, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    have hi3v := DnsResponderStore.add_val hi3
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨⟨hm1.keeps, hm1.staged, hm1.qname_len, hm1.echo, hm1.qtype, hm1.qclass, hm1.opt, hm1.room⟩, stepIn_done L⟩
    · rename_i hg3
      have hi3le : i3.val ≤ 255 := by
        simp only [responder.names.NAME_MAX, gt_iff_lt, not_lt] at hg3; scalar_tac
      obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
      obtain ⟨hm2, ho2, hn2⟩ := stage_again_moves MI hlaw s1 rp1 at_ pre k hm1.staged L hL1 h2
      have hL2 := hm2.keeps.stageLen hL1 hlaw
      simp only [uncurry_apply_pair] at h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1.trans hm2, stepIn_err L _⟩
      · rename_i nm
        obtain ⟨⟨o3, s3, rp3⟩, h3, h⟩ := bind_eq_ok h
        obtain ⟨hm3, ho3, hn3⟩ := stage_octets_moves MI hlaw s2 rp2 _ _ k hm2.staged L hL2 h3
        simp only [uncurry_apply_pair] at h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨(hm1.trans hm2).trans hm3, stepIn_err L _⟩
        · rename_i hnone
          obtain ⟨a3, rfl⟩ : ∃ a3, o3 = some a3 := by
            cases o3 with
            | none => exact absurd rfl hnone
            | some a3 => exact ⟨a3, rfl⟩
          obtain ⟨e2, e2s, e2L⟩ := ho2 nm rfl
          obtain ⟨e3, e3s, e3L⟩ := ho3 a3 rfl
          obtain ⟨i4, -, h⟩ := bind_eq_ok h
          obtain ⟨i5, -, h⟩ := bind_eq_ok h
          obtain ⟨i6, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨r4, s4, rp4⟩, h4, h⟩ := bind_eq_ok h
          have hm4 := push_moves MI hlaw s3 rp3 _ _ k hm3.staged h4
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf1, -, h⟩ := bind_eq_ok h
          split at h
          · split at h
            · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨((hm1.trans hm2).trans hm3).trans hm4, stepIn_done L⟩
            · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              refine ⟨((hm1.trans hm2).trans hm3).trans hm4, fun a l hal => ?_⟩
              rcases hal with hal | hal
              · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
                obtain ⟨rfl, rfl⟩ := hal
                rw [e3] at e3L
                exact ⟨by omega, by omega⟩
              · cases hal
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨((hm1.trans hm2).trans hm3).trans hm4, stepIn_res hr2⟩
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hm1, stepIn_res hr2⟩

theorem node_loop0_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (z at_ : Usize) (qtype : U16) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → k ≤ rp.staged.val → StageLen MI s L →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      Moves MI k s rp s' rp' ∧ StepIn L r := by
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hk hL h
    rw [responder.resolve.Server.node_loop0] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hm1 := negative_moves MI hlaw s rp z _ k hk L hL h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, -, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_done L⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_res hr2⟩
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hm1 := additional_moves MI hlaw k L s rp hk hL h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, -, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_done L⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_res hr2⟩
  | succ n ih =>
    intro s rp added i r s' rp' hn hk hL h
    rw [responder.resolve.Server.node_loop0] at h
    split at h
    · obtain ⟨row, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨hm1, -⟩ := add_moves MI hlaw s rp _ i _ k hk L hL h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, -, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨hm2, hs2⟩ := ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) hm1.staged
                (hm1.keeps.stageLen hL hlaw) h
              exact ⟨hm1.trans hm2, hs2⟩
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hm1, stepIn_res hr2⟩
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            have hm1 := add_once_moves MI hlaw k L s rp i hk hL h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, -, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨hm2, hs2⟩ := ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) hm1.staged
                (hm1.keeps.stageLen hL hlaw) h
              exact ⟨hm1.trans hm2, hs2⟩
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hm1, stepIn_res hr2⟩
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp added i1 r s' rp' (by omega) hk hL h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hk hL h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hm1 := negative_moves MI hlaw s rp z _ k hk L hL h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, -, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_done L⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_res hr2⟩
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hm1 := additional_moves MI hlaw k L s rp hk hL h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, -, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_done L⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_res hr2⟩

theorem node_loop1_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (z at_ : Usize) (qtype : U16) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → k ≤ rp.staged.val → StageLen MI s L →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      Moves MI k s rp s' rp' ∧ StepIn L r := by
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hk hL h
    rw [responder.resolve.Server.node_loop1] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hm1 := negative_moves MI hlaw s rp z _ k hk L hL h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, -, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_done L⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_res hr2⟩
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hm1 := additional_moves MI hlaw k L s rp hk hL h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, -, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_done L⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_res hr2⟩
  | succ n ih =>
    intro s rp added i r s' rp' hn hk hL h
    rw [responder.resolve.Server.node_loop1] at h
    split at h
    · obtain ⟨row, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨hm1, -⟩ := add_moves MI hlaw s rp _ i _ k hk L hL h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, -, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨hm2, hs2⟩ := ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) hm1.staged
                (hm1.keeps.stageLen hL hlaw) h
              exact ⟨hm1.trans hm2, hs2⟩
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hm1, stepIn_res hr2⟩
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            have hm1 := add_once_moves MI hlaw k L s rp i hk hL h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, -, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨hm2, hs2⟩ := ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) hm1.staged
                (hm1.keeps.stageLen hL hlaw) h
              exact ⟨hm1.trans hm2, hs2⟩
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hm1, stepIn_res hr2⟩
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp added i1 r s' rp' (by omega) hk hL h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hk hL h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hm1 := negative_moves MI hlaw s rp z _ k hk L hL h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, -, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_done L⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_res hr2⟩
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hm1 := additional_moves MI hlaw k L s rp hk hL h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, -, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_done L⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_res hr2⟩


theorem done_or_res {MI : responder.Memory M Z R B O S X} {k L : Nat} {s s1 s' : responder.Server M Z R B O S X}
    {rp rp1 rp' : responder.write.Reply} {r1 : core.result.Result Unit responder.resolve.Full}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    (hm1 : Moves MI k s rp s1 rp1)
    (h : (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok responder.resolve.Step.Done, s1, rp1)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          responder.resolve.Step (core.convert.FromSame responder.resolve.Full) residual
        ok (r2, s1, rp1)) = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  obtain ⟨cf, -, h⟩ := bind_eq_ok h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hm1, stepIn_done L⟩
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hm1, stepIn_res hr2⟩

/-- `wildcard`: the rows of the wildcard with the name as owner; the CNAME's
target it goes on to follow lies inside the stage. -/
theorem wildcard_loop_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (z at_ len star : Usize) (qtype : U16) (cname : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
      (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → k ≤ rp.staged.val → StageLen MI s L → RowsShort MI s →
      (∀ a l, next = some (a, l) → a.val + l.val ≤ L ∧ l.val ≤ 65535) →
      responder.resolve.Server.wildcard_loop MI s rp z at_ len star qtype cname next added i = ok (r, s', rp') →
      Moves MI k s rp s' rp' ∧ StepIn L r := by
  intro n
  induction n with
  | zero =>
    intro s rp next added i r s' rp' hn hk hL hrd hnx h
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hm1 := negative_moves MI hlaw s rp z _ k hk L hL h1
        simp only [uncurry_apply_pair] at h
        exact done_or_res hm1 h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hm1 := additional_moves MI hlaw k L s rp hk hL h1
        simp only [uncurry_apply_pair] at h
        exact done_or_res hm1 h
    · rename_i p hp
      obtain ⟨a, l⟩ := hp
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨Moves.refl MI s rp hk, fun a' l' hal => ?_⟩
      rcases hal with hal | hal
      · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
        obtain ⟨rfl, rfl⟩ := hal
        exact hnx a l rfl
      · cases hal
  | succ n ih =>
    intro s rp next added i r s' rp' hn hk hL hrd hnx h
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    split at h
    · rename_i hil
      have hil' : i.val < s.records_len.val := by scalar_tac
      obtain ⟨row, hrow, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hm1, hb1⟩ := add_moves MI hlaw s rp _ i _ k hk L hL h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rename_i val
            have hr1 := branch_cont hcf
            obtain ⟨a1, -, h⟩ := bind_eq_ok h
            obtain ⟨next1, hnext1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            have hnx1 : ∀ a l, next1 = some (a, l) → a.val + l.val ≤ L ∧ l.val ≤ 65535 := by
              intro a l ha
              split at hnext1
              · rw [ok.injEq] at hnext1; subst hnext1
                simp only [Option.some.injEq, Prod.mk.injEq] at ha
                obtain ⟨rfl, rfl⟩ := ha
                exact ⟨hb1 row hrow val hr1, hrd i row hil' hrow⟩
              · rw [ok.injEq] at hnext1; subst hnext1; exact hnx a l ha
            obtain ⟨hm2, hs2⟩ := ih s1 rp1 next1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
              hm1.staged (hm1.keeps.stageLen hL hlaw) (hm1.keeps.rowsShort hrd) hnx1 h
            exact ⟨hm1.trans hm2, hs2⟩
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨hm1, stepIn_res hr2⟩
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp next added i1 r s' rp' (by omega) hk hL hrd hnx h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp next added i1 r s' rp' (by omega) hk hL hrd hnx h
    · split at h
      · split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          have hm1 := negative_moves MI hlaw s rp z _ k hk L hL h1
          simp only [uncurry_apply_pair] at h
          exact done_or_res hm1 h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          have hm1 := additional_moves MI hlaw k L s rp hk hL h1
          simp only [uncurry_apply_pair] at h
          exact done_or_res hm1 h
      · rename_i hp p
        obtain ⟨a, l⟩ := p
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨Moves.refl MI s rp hk, fun a' l' hal => ?_⟩
        rcases hal with hal | hal
        · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
          obtain ⟨rfl, rfl⟩ := hal
          exact hnx a l rfl
        · cases hal

/-- `nxdomain`: NXDOMAIN with the SOA, or the name handed back as missing. -/
theorem nxdomain_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z at_ len : Usize)
    (ask : responder.Ask) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) (hin : at_.val + len.val ≤ L ∧ len.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  unfold responder.resolve.Server.nxdomain at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    have hm1 := negative_moves MI hlaw s { rp with blocked := true } z _ k hk L hL h1
    simp only [uncurry_apply_pair] at h
    exact done_or_res ⟨hm1.keeps, hm1.staged, hm1.qname_len, hm1.echo, hm1.qtype, hm1.qclass, hm1.opt, hm1.room⟩ h
  · obtain ⟨b1, -, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨Moves.refl MI s rp hk, fun a l hal => ?_⟩
      rcases hal with hal | hal
      · cases hal
      · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Missing.injEq] at hal
        obtain ⟨rfl, rfl⟩ := hal
        exact hin
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hm1 := negative_moves MI hlaw s rp z _ k hk L hL h1
      simp only [uncurry_apply_pair] at h
      exact done_or_res hm1 h

/-- `closest`: the wildcard at the closest encloser, or NXDOMAIN. -/
theorem closest_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z : Usize)
    (nm : Usize × Usize) (ancestor : Usize) (ask : responder.Ask) (hk : k ≤ rp.staged.val)
    (hL : StageLen MI s L) (hrd : RowsShort MI s) (hin : nm.1.val + nm.2.val ≤ L ∧ nm.2.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.closest MI s rp z nm ancestor ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  obtain ⟨at_, len⟩ := nm
  unfold responder.resolve.Server.closest at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨rest, -, h⟩ := bind_eq_ok h
  obtain ⟨x, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨o1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  obtain ⟨hm1, -, -⟩ := stage_len_moves MI hlaw s rp x _ _ k hk L hL h1
  have hL1 := hm1.keeps.stageLen hL hlaw
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hm1, stepIn_err L _⟩
  · obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨hm2, -, -⟩ := stage_again_moves MI hlaw s1 rp1 _ _ k hm1.staged L hL1 h2
    have hL2 := hm2.keeps.stageLen hL1 hlaw
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hm1.trans hm2, stepIn_err L _⟩
    · obtain ⟨st2, -, h⟩ := bind_eq_ok h
      obtain ⟨b2, -, h⟩ := bind_eq_ok h
      split at h
      · unfold responder.resolve.Server.wildcard at h
        obtain ⟨bb, -, h⟩ := bind_eq_ok h
        obtain ⟨hm3, hs3⟩ := wildcard_loop_moves MI hlaw k L z at_ len rp.staged rp2.qtype _ _ s2 rp2 none 0#i32
          0#usize r s' rp' le_rfl hm2.staged hL2 ((hm1.trans hm2).keeps.rowsShort hrd) (fun _ _ h => by cases h) h
        exact ⟨(hm1.trans hm2).trans hm3, hs3⟩
      · have hm2' : Moves MI k s rp s2 { rp2 with staged := rp.staged } :=
          ⟨(hm1.trans hm2).keeps, hk, (hm1.trans hm2).qname_len, (hm1.trans hm2).echo, (hm1.trans hm2).qtype,
            (hm1.trans hm2).qclass, (hm1.trans hm2).opt, (hm1.trans hm2).room⟩
        obtain ⟨hm3, hs3⟩ := nxdomain_moves MI hlaw k L s2 { rp2 with staged := rp.staged } z at_ len ask hk
          hL2 hin h
        exact ⟨hm2'.trans hm3, hs3⟩

/-- `absent`: the closest encloser's wildcard, or NXDOMAIN. -/
theorem absent_loop_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (z at_ len : Usize) (ask : responder.Ask)
    (stage : Slice U8) (labels : Usize) (hL : StageLen MI s L) (hrd : RowsShort MI s)
    (hin : at_.val + len.val ≤ L ∧ len.val ≤ 65535) :
    ∀ m (rp : responder.write.Reply) (j : Usize) r s' rp', labels.val + 1 - j.val ≤ m →
      k ≤ rp.staged.val →
      responder.resolve.Server.absent_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config
        s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections
        s.scratch rp z at_ len ask stage labels j = ok (r, s', rp') →
      Moves MI k s rp s' rp' ∧ StepIn L r := by
  intro m
  induction m with
  | zero =>
    intro rp j r s' rp' hn hk h
    rw [responder.resolve.Server.absent_loop] at h
    have : ¬ j ≤ labels := by scalar_tac
    simp only [this, ↓reduceIte] at h
    exact nxdomain_moves MI hlaw k L s rp z at_ len ask hk hL hin h
  | succ m ih =>
    intro rp j r s' rp' hn hk h
    rw [responder.resolve.Server.absent_loop] at h
    split at h
    · obtain ⟨anc, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · exact closest_moves MI hlaw k L s rp z (at_, len) anc ask hk hL hrd hin h
      · obtain ⟨j1, hj1, h⟩ := bind_eq_ok h
        have := add_one_val hj1
        exact ih rp j1 r s' rp' (by omega) hk h
    · exact nxdomain_moves MI hlaw k L s rp z at_ len ask hk hL hin h

theorem absent_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z at_ len : Usize)
    (ask : responder.Ask) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) (hrd : RowsShort MI s)
    (hin : at_.val + len.val ≤ L ∧ len.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  unfold responder.resolve.Server.absent at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨labels, -, h⟩ := bind_eq_ok h
  exact absent_loop_moves MI hlaw k L s z at_ len ask st labels hL hrd hin _ rp 1#usize r s' rp' le_rfl hk h

/-- `node`: the name's CNAME, whose target lies inside the stage; or the
rows the QTYPE selects, or NODATA. -/
theorem first_at_lt (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize)
    (x : Slice U8) (a : Usize) (kind : Option U16) :
    ∀ n (i c : Usize), s.records_len.val - i.val ≤ n →
      responder.store.Server.first_at_loop MI s z x a kind i = ok (some c) → c.val < s.records_len.val := by
  intro n
  induction n with
  | zero =>
    intro i c hn h
    rw [responder.store.Server.first_at_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    simp at h
  | succ n ih =>
    intro i c hn h
    rw [responder.store.Server.first_at_loop] at h
    split at h
    · rename_i hil
      obtain ⟨row, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨ko, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        split at h
        · simp only [ok.injEq, Option.some.injEq] at h; subst h; scalar_tac
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih i1 c (by omega) h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih i1 c (by omega) h
    · simp at h

theorem node_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z at_ len : Usize)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) (hrd : RowsShort MI s)
    {r s' rp'} (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  unfold responder.resolve.Server.node at h
  obtain ⟨bb, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨st, -, h⟩ := bind_eq_ok h
    obtain ⟨o, hfa, h⟩ := bind_eq_ok h
    split at h
    · exact node_loop0_moves MI hlaw k L z at_ _ _ _ s rp 0#i32 0#usize r s' rp' le_rfl hk hL h
    · rename_i c
      have hcl : c.val < s.records_len.val := by
        unfold responder.store.Server.first_at at hfa
        exact first_at_lt MI s z _ _ _ _ 0#usize c le_rfl hfa
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨hm1, hb1⟩ := add_moves MI hlaw s rp _ c _ k hk L hL h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rename_i val
        have hr1 := branch_cont hcf
        obtain ⟨row, hrow, h⟩ := bind_eq_ok h
        rw [hm1.keeps.record] at hrow
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨hm1, fun a l hal => ?_⟩
        rcases hal with hal | hal
        · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
          obtain ⟨rfl, rfl⟩ := hal
          exact ⟨hb1 row hrow val hr1, hrd c row hcl hrow⟩
        · cases hal
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hm1, stepIn_res hr2⟩
  · exact node_loop1_moves MI hlaw k L z at_ _ _ _ s rp 0#i32 0#usize r s' rp' le_rfl hk hL h


theorem moves_aa {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {b : Bool} (h : Moves MI k s { rp with aa := b } s' rp') :
    Moves MI k s rp s' rp' :=
  ⟨h.keeps, h.staged, h.qname_len, h.echo, h.qtype, h.qclass, h.opt, h.room⟩

/-- One name of the answer: what `one_name` keeps, and the name it goes on
to follow or hands back lies inside the stage. -/
theorem one_name_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize)
    (first : Bool) (ask : responder.Ask) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L)
    (hrd : RowsShort MI s) (hin : at_.val + len.val ≤ L ∧ len.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r := by
  unfold responder.resolve.Server.one_name at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨⟨Keeps.refl MI k s, hk, rfl, rfl, rfl, rfl, rfl, id⟩, stepIn_done L⟩
  · obtain ⟨st, -, h⟩ := bind_eq_ok h
    obtain ⟨zone, -, h⟩ := bind_eq_ok h
    split at h
    · split at h
      · obtain ⟨⟨s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        unfold responder.resolve.Server.outside at h1
        obtain ⟨st1, -, h1⟩ := bind_eq_ok h1
        obtain ⟨b1, -, h1⟩ := bind_eq_ok h1
        simp only [uncurry_apply_pair] at h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        split at h1 <;>
        · rw [ok.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact ⟨⟨Keeps.refl MI k s, hk, rfl, rfl, rfl, rfl, rfl, id⟩, stepIn_done L⟩
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨Moves.refl MI s rp hk, stepIn_done L⟩
    · obtain ⟨z, -, h⟩ := bind_eq_ok h
      obtain ⟨o, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨b1, -, h⟩ := bind_eq_ok h
        obtain ⟨b2, -, h⟩ := bind_eq_ok h
        split at h
        · have := node_moves MI hlaw k L s { rp with aa := b1 } z at_ len hk hL hrd h
          exact ⟨moves_aa this.1, this.2⟩
        · obtain ⟨b3, -, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            have hm1 := moves_aa (negative_moves MI hlaw s { rp with aa := b1 } z _ k hk L hL h1)
            simp only [uncurry_apply_pair] at h
            exact done_or_res hm1 h
          · obtain ⟨o1, -, h⟩ := bind_eq_ok h
            split at h
            · have := absent_moves MI hlaw k L s { rp with aa := b1 } z at_ len ask hk hL hrd hin h
              exact ⟨moves_aa this.1, this.2⟩
            · have := dname_moves MI hlaw k L s { rp with aa := b1 } _ at_ len hk hL h
              exact ⟨moves_aa this.1, this.2⟩
      · obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨b2, -, h⟩ := bind_eq_ok h
          have := node_moves MI hlaw k L s { rp with aa := b2 } z at_ len hk hL hrd h
          exact ⟨moves_aa this.1, this.2⟩
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          have hm1 := referral_moves MI hlaw k L s rp z _ hk hL h1
          simp only [uncurry_apply_pair] at h
          exact done_or_res hm1 h

/-- The loop of `follow`. -/
theorem follow_loop_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (ask : responder.Ask) (turns : Usize) :
    ∀ m (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (at_ len : Usize) (first : Bool)
      (turn : Usize) r s' rp', turns.val - turn.val ≤ m → k ≤ rp.staged.val → StageLen MI s L →
      RowsShort MI s → at_.val + len.val ≤ L ∧ len.val ≤ 65535 →
      responder.resolve.Server.follow_loop MI s rp ask at_ len first turns turn = ok (r, s', rp') →
      Moves MI k s rp s' rp' ∧ StepIn L r ∧ ∀ a l, r ≠ .Ok (.Next a l) := by
  intro m
  induction m with
  | zero =>
    intro s rp at_ len first turn r s' rp' hn hk hL hrd hin h
    rw [responder.resolve.Server.follow_loop] at h
    simp only [lt_false (by omega : turns.val ≤ turn.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨Moves.refl MI s rp hk, stepIn_err L _, fun _ _ h => by cases h⟩
  | succ m ih =>
    intro s rp at_ len first turn r s' rp' hn hk hL hrd hin h
    rw [responder.resolve.Server.follow_loop] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨hm1, hs1⟩ := one_name_moves MI hlaw k L s rp at_ len first ask hk hL hrd hin h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rename_i val
        have hr1 := branch_cont hcf
        split at h
        · rename_i nx nl
          obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
          have := add_one_val ht1
          obtain ⟨hm2, hs2, hn2⟩ := ih s1 rp1 nx nl false t1 r s' rp' (by omega) hm1.staged
            (hm1.keeps.stageLen hL hlaw) (hm1.keeps.rowsShort hrd) (hs1 nx nl (Or.inl (by rw [hr1]))) h
          exact ⟨hm1.trans hm2, hs2, hn2⟩
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨hm1, stepIn_done L, fun _ _ h => by cases h⟩
        · rename_i ma ml
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [← hr1]
          exact ⟨hm1, hs1, fun _ _ h => by rw [hr1] at h; cases h⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        exact ⟨hm1, stepIn_err L e, fun _ _ h => by cases h⟩
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨Moves.refl MI s rp hk, stepIn_err L _, fun _ _ h => by cases h⟩

/-- `Server::follow`, the zone lookup, keeps the server but the stage and
sections arenas (their lengths and the stage's first `k` octets too, for any
`k` up to the octets staged), keeps the reply's question and OPT and stages
at least `k` octets; a name it hands back as missing lies inside the
stage. -/
theorem follow_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (ask : responder.Ask)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) (hrd : RowsShort MI s)
    (hin : rp.qname_len.val ≤ L ∧ rp.qname_len.val ≤ 65535)
    {r s' rp'} (h : responder.resolve.Server.follow MI s rp ask = ok (r, s', rp')) :
    Moves MI k s rp s' rp' ∧ StepIn L r ∧ ∀ a l, r ≠ .Ok (.Next a l) := by
  unfold responder.resolve.Server.follow at h
  obtain ⟨sec, -, h⟩ := bind_eq_ok h
  obtain ⟨turns, -, h⟩ := bind_eq_ok h
  exact follow_loop_moves MI hlaw k L ask turns _ s rp 0#usize rp.qname_len true 0#usize r s' rp' le_rfl hk hL
    hrd (by simpa using hin) h

end DnsResponderLookupFrame
