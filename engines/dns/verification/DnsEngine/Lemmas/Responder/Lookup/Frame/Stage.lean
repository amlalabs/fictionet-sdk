import DnsEngine.Lemmas.Responder.Finish.Emit
import DnsEngine.Lemmas.Responder.Store.Shared
import DnsEngine.Lemmas.Responder.Store.SameData
import DnsEngine.Effect.Responder.Write.Stage
import DnsEngine.Effect.Responder.Write.StageOctets
import DnsEngine.Effect.Responder.Write.StageAgain
import DnsEngine.Effect.Responder.Write.Put
import DnsEngine.Effect.Responder.Resolve.Push
import DnsEngine.Effect.Responder.Resolve.Add
import DnsEngine.Effect.Responder.Resolve.Negative
import DnsEngine.Effect.Responder.Resolve.Addresses
import DnsEngine.Effect.Responder.Resolve.AddressesOf
import DnsEngine.Effect.Responder.Resolve.Referral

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
    Keeps MI k s s := by
  refine ⟨s.arenas.stage, s.arenas.sections, rfl, ?_⟩
  exact ⟨fun st h => ⟨st, h, rfl, rfl⟩, fun rs h => ⟨rs, h, rfl⟩⟩

/-- `Keeps`, from the stage and sections arenas `t` and `t2` the server
holds now. -/
theorem Keeps.intro {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (t : S) (t2 : X) (eq : s' = { s with arenas := { s.arenas with stage := t, sections := t2 } })
    (stage : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length ∧
        st'.val.take k = st.val.take k)
    (sections : ∀ rs, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rs →
      ∃ rs', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok rs' ∧
        rs'.length = rs.length) :
    Keeps MI k s s' := by
  refine ⟨t, t2, eq, ?_⟩
  exact ⟨stage, sections⟩

theorem Keeps.trans {MI : responder.Memory M Z R B O S X} {k : Nat} {s s1 s2 : responder.Server M Z R B O S X}
    (h1 : Keeps MI k s s1) (h2 : Keeps MI k s1 s2) : Keeps MI k s s2 := by
  obtain ⟨t, t2, rfl, _hr15⟩ := h1; obtain ⟨hst, hsec⟩ := _hr15
  obtain ⟨u, u2, rfl, _hr14⟩ := h2; obtain ⟨hst', hsec'⟩ := _hr14
  refine Keeps.intro u u2 rfl (fun st h => ?_) (fun rs h => ?_)
  · obtain ⟨st', h', hl, ht⟩ := hst st h
    obtain ⟨st'', h'', hl', ht'⟩ := hst' st' h'
    exact ⟨st'', h'', hl'.trans hl, ht'.trans ht⟩
  · obtain ⟨rs', h', hl⟩ := hsec rs h
    obtain ⟨rs'', h'', hl'⟩ := hsec' rs' h'
    exact ⟨rs'', h'', hl'.trans hl⟩

theorem Keeps.mono {MI : responder.Memory M Z R B O S X} {k k' : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') (hk : k' ≤ k) : Keeps MI k' s s' := by
  obtain ⟨t, t2, rfl, _hr13⟩ := h; obtain ⟨hst, hsec⟩ := _hr13
  refine Keeps.intro t t2 rfl (fun st hs => ?_) hsec
  obtain ⟨st', h', hl, ht⟩ := hst st hs
  refine ⟨st', h', hl, ?_⟩
  have := congrArg (List.take k') ht
  simpa [List.take_take, Nat.min_eq_left hk] using this

theorem Keeps.frame {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') : DnsResponderBare.Frame MI s s' := by
  obtain ⟨t, t2, rfl, _hr12⟩ := h; obtain ⟨hst, hsec⟩ := _hr12
  refine ⟨t, t2, s.scratch, ?_⟩
  exact ⟨rfl, fun st h => by obtain ⟨st', h', hl, -⟩ := hst st h; exact ⟨st', h', hl⟩, hsec⟩

/-- The stage's length, kept by `Keeps`. -/
theorem Keeps.stage {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) :
    ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s'.arenas.stage = ok st' ∧
      st'.length = st.length ∧ st'.val.take k = st.val.take k := by
  obtain ⟨t, t2, rfl, _hr11⟩ := h; obtain ⟨hs, -⟩ := _hr11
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
  obtain ⟨t, t2, rfl, _hr10⟩ := h; obtain ⟨-, hsec⟩ := _hr10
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
  {
    keeps := Keeps.refl MI k s,
    staged := hk,
    qname_len := rfl,
    echo := rfl,
    qtype := rfl,
    qclass := rfl,
    opt := rfl,
    room := id }

theorem Moves.trans {MI : responder.Memory M Z R B O S X} {k : Nat} {s s1 s2 : responder.Server M Z R B O S X}
    {rp rp1 rp2 : responder.write.Reply} (h1 : Moves MI k s rp s1 rp1) (h2 : Moves MI k s1 rp1 s2 rp2) :
    Moves MI k s rp s2 rp2 :=
  {
    keeps := h1.keeps.trans h2.keeps,
    staged := h2.staged,
    qname_len := h2.qname_len.trans h1.qname_len,
    echo := h2.echo.trans h1.echo,
    qtype := h2.qtype.trans h1.qtype,
    qclass := h2.qclass.trans h1.qclass,
    opt := h2.opt.trans h1.opt,
    room := (fun h => h2.room (h1.room h)) }

/-! ## The stage and the sections -/

theorem copied_take (x out : List U8) (fr dst i k : Nat) (hk : k ≤ dst) (hd : dst ≤ out.length) :
    (DnsResponderEcho.copied x out fr dst i).take k = out.take k := by
  unfold DnsResponderEcho.copied
  rw [List.append_assoc, List.take_append_of_le_length (by simp; omega)]
  simp [List.take_take, Nat.min_eq_left hk]

theorem slice_len_le (x : Slice U8) : x.length ≤ Usize.max := by
  have := x.property; simp only [Slice.length]; omega

theorem Moves.of_keeps {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} (h : Keeps MI k s s') (hk : k ≤ rp'.staged.val)
    (h1 : rp'.qname_len = rp.qname_len) (h2 : rp'.echo = rp.echo) (h3 : rp'.qtype = rp.qtype)
    (h4 : rp'.qclass = rp.qclass) (h5 : rp'.opt = rp.opt) (h6 : Room MI s rp → Room MI s' rp') :
    Moves MI k s rp s' rp' :=
  {
    keeps := h,
    staged := hk,
    qname_len := h1,
    echo := h2,
    qtype := h3,
    qclass := h4,
    opt := h5,
    room := h6 }

/-- Copying `len` octets of `x` from `fr` into the stage at `dst`, at or past
its first `k` octets: the stage keeps its length and those octets, and a copy
that fits ends inside the stage. -/
theorem copy_keeps (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (x : Slice U8) (fr len dst : Usize) (k : Nat) (hk : k ≤ dst.val)
    {out out' : Slice U8} {back : Slice U8 → S} {b : Bool}
    (view : MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage = ok (out, back))
    (copy : responder.names.copy x fr len out dst = ok (b, out')) :
    Keeps MI k s { s with arenas := { s.arenas with stage := back out' } } ∧
      (b = true → dst.val + len.val ≤ out.length) ∧
      MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok out := by
  obtain ⟨out0, back0, hm, _hr9⟩ := hlaw.stage s.arenas.stage; obtain ⟨hr, hback⟩ := _hr9
  rw [hm, ok.injEq, Prod.mk.injEq] at view
  obtain ⟨e1, e2⟩ := view
  subst e1 e2
  obtain ⟨b1, out1, hc, _hr8⟩ := DnsResponderEcho.copy_spec x out0 fr len dst
    (slice_len_le out0) (slice_len_le x)
  obtain ⟨hiff, hb1, hb0⟩ := _hr8
  rw [hc, ok.injEq, Prod.mk.injEq] at copy
  obtain ⟨e3, e4⟩ := copy
  subst e3 e4
  have hl1 : out1.length = out0.length := by
    cases b1
    · rw [hb0 rfl]
    · simp only [Slice.length]; rw [hb1 rfl]
      exact DnsResponderEcho.copied_length _ _ _ _ _ (by have := (hiff.mp rfl).1; simpa [Slice.length] using this)
        (by have := (hiff.mp rfl).2; simpa [Slice.length] using this)
  refine ⟨Keeps.intro (back0 out1) s.arenas.sections rfl (fun st' h' => ?_) (fun rs h => ⟨rs, h, rfl⟩),
    fun hb => (hiff.mp hb).2, hr⟩
  rw [hr, ok.injEq] at h'; subst h'
  refine ⟨out1, hback out1 hl1, hl1, ?_⟩
  cases b1
  · rw [hb0 rfl]
  · rw [hb1 rfl]; exact copied_take _ _ _ _ _ _ hk (by have := (hiff.mp rfl).2; simp [Slice.length] at this; omega)

/-- `stage` appends `len` octets at the octets staged, or changes nothing. -/
theorem stage_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (x : Slice U8) (fr len : Usize)
    (k : Nat) (hk : k ≤ rp.staged.val) (st : Slice U8)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage MI s rp x fr len = ok (o, s', rp')) :
    Moves MI k s rp s' rp' ∧ (∀ a, o = some a → a = rp.staged ∧ rp'.staged.val = a.val + len.val ∧
      a.val + len.val ≤ st.length) ∧ (o = none → rp' = rp) := by
  cases (DnsEffect.Responder.Write.stage_effect MI s rp x fr len o s' rp').mp h with
  | @copied out out' back i view copy grown =>
    obtain ⟨hkeep, hfit, hr⟩ := copy_keeps MI hlaw s x fr len rp.staged k hk view copy
    rw [hst, ok.injEq] at hr; subst hr
    refine ⟨Moves.of_keeps hkeep (by show k ≤ i.val; omega) rfl rfl rfl rfl rfl (hkeep.room (le_refl _)),
      fun a ha => ?_, fun ha => (by cases ha)⟩
    cases ha
    exact ⟨rfl, grown, hfit rfl⟩
  | @refused out out' back view copy =>
    obtain ⟨hkeep, -, -⟩ := copy_keeps MI hlaw s x fr len rp.staged k hk view copy
    exact ⟨Moves.of_keeps hkeep hk rfl rfl rfl rfl rfl (hkeep.room (le_refl _)), fun a ha => (by cases ha),
      fun _ => rfl⟩


/-- The stage of `s` is `L` octets long. -/
def StageLen (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (L : Nat) : Prop :=
  ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → st.length = L

theorem Keeps.stageLen {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') {L : Nat} (hL : StageLen MI s L) (hlaw : DnsResponderArena.MemoryLawful MI) :
    StageLen MI s' L := by
  obtain ⟨st, _, _, _hr7⟩ := hlaw.stage s.arenas.stage; obtain ⟨hst, -⟩ := _hr7
  obtain ⟨st', h', hl, -⟩ := h.stage hst
  intro x hx
  rw [h', ok.injEq] at hx; subst hx
  rw [hl, hL st hst]

theorem Keeps.records_len {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') : s'.records_len = s.records_len := by
  obtain ⟨t, t2, rfl, _hr6⟩ := h; obtain ⟨-, -⟩ := _hr6; rfl

theorem Keeps.record {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') (i : Usize) :
    responder.store.Server.record MI s' i = responder.store.Server.record MI s i := by
  obtain ⟨t, t2, rfl, _hr5⟩ := h; obtain ⟨-, -⟩ := _hr5; rfl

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
  obtain ⟨st, _, _, _hr4⟩ := hlaw.stage s.arenas.stage; obtain ⟨hst, -⟩ := _hr4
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
  cases (DnsEffect.Responder.Write.stage_octets_effect MI s rp fr len o s' rp').mp h with
  | @copied x out out' back i read view copy grown =>
    obtain ⟨hkeep, hfit, hr⟩ := copy_keeps MI hlaw s x fr len rp.staged k hk view copy
    refine ⟨Moves.of_keeps hkeep (by show k ≤ i.val; omega) rfl rfl rfl rfl rfl (hkeep.room (le_refl _)),
      fun a ha => ?_, fun ha => (by cases ha)⟩
    cases ha
    exact ⟨rfl, grown, by rw [← hL out hr]; exact hfit rfl⟩
  | @refused x out out' back read view copy =>
    obtain ⟨hkeep, -, -⟩ := copy_keeps MI hlaw s x fr len rp.staged k hk view copy
    exact ⟨Moves.of_keeps hkeep hk rfl rfl rfl rfl rfl (hkeep.room (le_refl _)), fun a ha => (by cases ha),
      fun _ => rfl⟩

/-- `stage_again`'s copy keeps the stage's length and its octets before
`at_`. -/
theorem again_copy_keeps {fr len at_ i : Usize} {out out' : Slice U8}
    (h : DnsEffect.Responder.Write.AgainCopy fr len at_ i out out') :
    out'.length = out.length ∧ out'.val.take at_.val = out.val.take at_.val := by
  induction h with
  | done => exact ⟨rfl, rfl⟩
  | step more read inside write succ rest ih =>
    obtain ⟨hl, ht⟩ := ih
    refine ⟨by rw [hl]; simp only [Slice.length, write, List.length_set], ?_⟩
    rw [ht, write, List.take_set_of_le (by omega)]

/-- `stage_again` appends `len` octets of the stage from `fr` at the octets
staged, or changes nothing. -/
theorem stage_again_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (fr len : Usize)
    (k : Nat) (hk : k ≤ rp.staged.val) (L : Nat) (hL : StageLen MI s L)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage_again MI s rp fr len = ok (o, s', rp')) :
    Moves MI k s rp s' rp' ∧ (∀ a, o = some a → a = rp.staged ∧ rp'.staged.val = a.val + len.val ∧
      a.val + len.val ≤ L) ∧ (o = none → rp' = rp) := by
  obtain ⟨out0, back0, hm, _hr3⟩ := hlaw.stage s.arenas.stage; obtain ⟨hr, hback⟩ := _hr3
  cases (DnsEffect.Responder.Write.stage_again_effect MI s rp fr len o s' rp').mp h with
  | @copied out out' back i view source room copy grown =>
    rw [hm, ok.injEq, Prod.mk.injEq] at view
    obtain ⟨e1, e2⟩ := view
    subst e1 e2
    obtain ⟨hl1, ht1⟩ := again_copy_keeps copy
    have hkeep : Keeps MI k s { s with arenas := { s.arenas with stage := back0 out' } } := by
      refine Keeps.intro (back0 out') s.arenas.sections rfl (fun st h' => ?_) (fun rs h => ⟨rs, h, rfl⟩)
      rw [hr, ok.injEq] at h'; subst h'
      refine ⟨out', hback out' hl1, hl1, ?_⟩
      have := congrArg (List.take k) ht1
      simpa [List.take_take, Nat.min_eq_left hk] using this
    refine ⟨Moves.of_keeps hkeep (by show k ≤ i.val; omega) rfl rfl rfl rfl rfl id, fun a ha => ?_,
      fun ha => (by cases ha)⟩
    cases ha
    exact ⟨rfl, grown, by rw [← hL out0 hr]; omega⟩
  | @refused out back view below staged tooLong =>
    rw [hm, ok.injEq, Prod.mk.injEq] at view
    obtain ⟨e1, e2⟩ := view
    subst e1 e2
    have hkeep : Keeps MI k s { s with arenas := { s.arenas with stage := back0 out0 } } :=
      Keeps.intro (back0 out0) s.arenas.sections rfl
        (fun st h' => by rw [hr, ok.injEq] at h'; subst h'; exact ⟨out0, hback out0 rfl, rfl, rfl⟩)
        (fun rs h => ⟨rs, h, rfl⟩)
    exact ⟨Moves.of_keeps hkeep hk rfl rfl rfl rfl rfl id, fun a ha => (by cases ha), fun _ => rfl⟩

/-- `put` rewrites one row of the sections arena, or nothing. -/
theorem put_keeps (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (n : Usize) (rec : fictionet_proto_dns.dns_message.Record) (k : Nat)
    {b : Bool} {s' : responder.Server M Z R B O S X}
    (h : responder.write.Server.put MI s n rec = ok (b, s')) : Keeps MI k s s' := by
  obtain ⟨rows0, back0, hm, _hr2⟩ := hlaw.sections s.arenas.sections; obtain ⟨hr, hback⟩ := _hr2
  cases (DnsEffect.Responder.Write.put_effect MI s n rec b s').mp h with
  | @outside rows back view out =>
    rw [hm, ok.injEq, Prod.mk.injEq] at view
    obtain ⟨e1, e2⟩ := view
    subst e1 e2
    exact Keeps.intro s.arenas.stage (back0 rows0) rfl (fun st h => ⟨st, h, rfl, rfl⟩)
      (fun rs h => by rw [hr, ok.injEq] at h; subst h; exact ⟨_, hback _ rfl, rfl⟩)
  | @stored rows back view inside =>
    rw [hm, ok.injEq, Prod.mk.injEq] at view
    obtain ⟨e1, e2⟩ := view
    subst e1 e2
    exact Keeps.intro s.arenas.stage (back0 (rows0.set n rec)) rfl (fun st h => ⟨st, h, rfl, rfl⟩)
      (fun rs h => by
        rw [hr, ok.injEq] at h; subst h
        exact ⟨rows0.set n rec, hback _ (by simp [Slice.set, Slice.setAtNat, Slice.length]),
          by simp [Slice.set, Slice.setAtNat, Slice.length]⟩)

/-- `push` puts one row in a section, or nothing. -/
theorem push_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (part : responder.resolve.Part)
    (rec : fictionet_proto_dns.dns_message.Record) (k : Nat) (hk : k ≤ rp.staged.val)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.push MI s rp part rec = ok (r, s', rp')) : Moves MI k s rp s' rp' := by
  cases (DnsEffect.Responder.Resolve.push_effect s rp part rec r s' rp').mp h with
  | full view fits over => exact Moves.refl MI s rp hk
  | refused view room at_ put =>
    have hkp := put_keeps MI hlaw s _ rec k put
    exact Moves.of_keeps hkp hk rfl rfl rfl rfl rfl (hkp.room (le_refl _))
  | @pushed rows n s1 rp1 view room at_ put grown =>
    have hkp := put_keeps MI hlaw s n rec k put
    -- the guard: the records, one more, and the OPT row's place fit
    have hneed : rp.answers.val + rp.authorities.val + rp.glue.val + rp.extra.val + 2 ≤ rows.length := by
      have := DnsEffect.Responder.Resolve.optRow_le rp
      simp only [DnsEffect.Responder.Resolve.needed] at room
      omega
    have hroom : Room MI s rp → Room MI s' rp' := by
      intro _
      obtain ⟨t, t2, he, _hr1⟩ := hkp; obtain ⟨-, hs2⟩ := _hr1
      obtain ⟨rs', h', hl'⟩ := hs2 rows view
      refine ⟨rs', by rw [he]; exact h', ?_⟩
      cases grown <;> dsimp only <;> omega
    cases grown <;> exact Moves.of_keeps hkp hk rfl rfl rfl rfl rfl hroom

/-- How `add` names the row's owner keeps the server and the reply. -/
theorem named_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {row : responder.RecordRow}
    {owner : responder.resolve.Owner} {o : Option (Usize × Usize)} {s1 : responder.Server M Z R B O S X}
    {rp1 : responder.write.Reply} (k L : Nat) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L)
    (named : DnsEffect.Responder.Resolve.Add.Named MI s rp row owner o s1 rp1) : Moves MI k s rp s1 rp1 := by
  cases named with
  | own stage end_ => exact (stage_octets_moves MI hlaw s rp _ _ k hk L hL stage).1
  | ownFull stage => exact (stage_octets_moves MI hlaw s rp _ _ k hk L hL stage).1
  | staged end_ => exact Moves.refl MI s rp hk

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
  cases (DnsEffect.Responder.Resolve.add_effect MI s rp part i owner r s' rp').mp h with
  | noOwner read named => exact ⟨named_moves MI hlaw k L hk hL named, fun _ _ d hd => by cases hd⟩
  | noData read named stage =>
    have hm1 := named_moves MI hlaw k L hk hL named
    have hm2 := (stage_octets_moves MI hlaw _ _ _ _ k hm1.staged L (hm1.keeps.stageLen hL hlaw) stage).1
    exact ⟨hm1.trans hm2, fun _ _ d hd => by cases hd⟩
  | @pushed row at_ e data de s1 s2 s3 rp1 rp2 rp3 rec r0 read named stage dataEnd built push =>
    have hm1 := named_moves MI hlaw k L hk hL named
    obtain ⟨hm2, ho2, -⟩ :=
      stage_octets_moves MI hlaw _ _ _ _ k hm1.staged L (hm1.keeps.stageLen hL hlaw) stage
    have hm3 := push_moves MI hlaw s2 rp2 part rec k hm2.staged push
    refine ⟨(hm1.trans hm2).trans hm3, fun row' hrow' d hd => ?_⟩
    rw [read, ok.injEq] at hrow'; subst hrow'
    cases r0 with
    | Ok u =>
      simp only [DnsEffect.Responder.Resolve.withData, core.result.Result.Ok.injEq] at hd
      subst hd
      exact (ho2 data rfl).2.2
    | Err u => simp only [DnsEffect.Responder.Resolve.withData] at hd; cases hd

/-- `negative` stages the zone's SOA in the authority section and sets its
TTL, or ends with `Full`. -/
theorem negative_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z : Usize) (rcode : U16)
    (k : Nat) (hk : k ≤ rp.staged.val) (L : Nat) (hL : StageLen MI s L)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s rp z rcode = ok (r, s', rp')) : Moves MI k s rp s' rp' := by
  -- the RCODE `negative` sets is not a field `Moves` keeps
  have conv : ∀ {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply},
      Moves MI k s { rp with rcode := rcode } s1 rp1 → Moves MI k s rp s1 rp1 := fun hm1 =>
    Moves.of_keeps hm1.keeps hm1.staged hm1.qname_len hm1.echo hm1.qtype hm1.qclass hm1.opt hm1.room
  cases (DnsEffect.Responder.Resolve.negative_effect MI s rp z rcode r s' rp').mp h with
  | full soa add => exact conv (add_moves MI hlaw s { rp with rcode := rcode } _ _ _ k hk L hL add).1
  | added soa add fits last readRow put =>
    have hm1 := conv (add_moves MI hlaw s { rp with rcode := rcode } _ _ _ k hk L hL add).1
    have hk2 := put_keeps MI hlaw _ _ _ k put
    exact hm1.trans (Moves.of_keeps hk2 hm1.staged rfl rfl rfl rfl rfl (hk2.room (le_refl _)))

theorem add_one_val {i j : Usize} (h : i + 1#usize = ok j) : j.val = i.val + 1 := by
  have := DnsResponderStore.add_val h; simpa using this

theorem lt_false {a b : Usize} (h : b.val ≤ a.val) : ¬ a < b := by scalar_tac

/-- The walk of `addresses_of` adds address rows, or ends with `Full`. -/
theorem addresses_of_walk_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) {t : Usize} {six : Bool} {cls : U16} {part : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {i : Usize}
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.AddressesOf.Walk MI t six cls part s rp i r s' rp') :
    k ≤ rp.staged.val → StageLen MI s L → Moves MI k s rp s' rp' := by
  induction w with
  | done past => intro hk _; exact Moves.refl MI _ _ hk
  | pass at_ step rest ih => exact ih
  | present at_ rrset record inReply step rest ih => exact ih
  | added at_ rrset record add step rest ih =>
    intro hk hL
    have hm1 := (add_moves MI hlaw _ _ _ _ _ k hk L hL add).1
    exact hm1.trans (ih hm1.staged (hm1.keeps.stageLen hL hlaw))
  | full at_ rrset record add => intro hk hL; exact (add_moves MI hlaw _ _ _ _ _ k hk L hL add).1

/-- `addresses_of` adds address rows, or ends with `Full`. -/
theorem addresses_of_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (t : Usize) (six : Bool)
    (cls : U16) (glue : Bool) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    Moves MI k s rp s' rp' :=
  addresses_of_walk_moves MI hlaw k L
    ((DnsEffect.Responder.Resolve.addresses_of_effect MI s rp t six cls glue r s' rp').mp h) hk hL

/-- The walk of `addresses` adds the addresses of the targets of its rows. -/
theorem addresses_walk_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) {stop : Usize} {pick : responder.resolve.Pick}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {n : Usize}
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Addresses.Walk MI stop pick s rp n r s' rp') :
    k ≤ rp.staged.val → StageLen MI s L → Moves MI k s rp s' rp' := by
  induction w with
  | done past => intro hk _; exact Moves.refl MI _ _ hk
  | noTarget at_ step rest ih => exact ih
  | notTaken at_ notTaken step rest ih => exact ih
  | taken at_ taken addrs step rest ih =>
    intro hk hL
    have hm1 := addresses_of_moves MI hlaw k L _ _ _ _ _ _ hk hL addrs
    exact hm1.trans (ih hm1.staged (hm1.keeps.stageLen hL hlaw))
  | full at_ taken addrs => intro hk hL; exact addresses_of_moves MI hlaw k L _ _ _ _ _ _ hk hL addrs

/-- `addresses` adds the addresses of the targets of rows `fr` to `upto`. -/
theorem addresses_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (fr upto : Usize)
    (pick : responder.resolve.Pick) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {r s' rp'}
    (h : responder.resolve.Server.addresses MI s rp fr upto pick = ok (r, s', rp')) :
    Moves MI k s rp s' rp' :=
  addresses_walk_moves MI hlaw k L
    ((DnsEffect.Responder.Resolve.addresses_effect MI s rp fr upto pick r s' rp').mp h) hk hL

theorem additional_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {r s' rp'}
    (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) : Moves MI k s rp s' rp' := by
  rw [DnsEffect.Responder.Resolve.additional_eq] at h
  exact addresses_moves MI hlaw k L s rp _ _ _ hk hL h

/-- The walk of `referral` puts the cut's NS rows in the authority section
and their addresses in the additional section. -/
theorem referral_walk_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) {z owner : Usize} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {i : Usize} {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Referral.Walk MI z owner s rp i r s' rp') :
    k ≤ rp.staged.val → StageLen MI s L → Moves MI k s rp s' rp' := by
  induction w with
  | pass cut step rest ih => exact ih
  | added cut add step rest ih =>
    intro hk hL
    have hm1 := (add_moves MI hlaw _ _ _ _ _ k hk L hL add).1
    exact hm1.trans (ih hm1.staged (hm1.keeps.stageLen hL hlaw))
  | full cut add => intro hk hL; exact (add_moves MI hlaw _ _ _ _ _ k hk L hL add).1
  | glueFull past stop_ glue => intro hk hL; exact addresses_moves MI hlaw k L _ _ _ _ _ hk hL glue
  | tail past stop_ glue others =>
    intro hk hL
    have hm1 := addresses_moves MI hlaw k L _ _ _ _ _ hk hL glue
    exact hm1.trans (addresses_moves MI hlaw k L _ _ _ _ _ hm1.staged (hm1.keeps.stageLen hL hlaw) others)

theorem referral_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z cut : Usize)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {r s' rp'}
    (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) : Moves MI k s rp s' rp' := by
  cases (DnsEffect.Responder.Resolve.referral_effect MI s rp z cut r s' rp').mp h with
  | mk read walk =>
    have hm := referral_walk_moves MI hlaw k L walk hk hL
    exact Moves.of_keeps hm.keeps hm.staged hm.qname_len hm.echo hm.qtype hm.qclass hm.opt hm.room

end DnsResponderLookupFrame
