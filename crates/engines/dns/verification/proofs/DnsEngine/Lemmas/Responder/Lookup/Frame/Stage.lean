import DnsEngine.Lemmas.Responder.Finish.Emit
import DnsEngine.Lemmas.Responder.Store.Shared
import DnsEngine.Lemmas.Responder.Store.SameData
import DnsEngine.Effect.Responder.Write.Stage
import DnsEngine.Effect.Responder.Names.Copy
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

/-- What the stage and sections arenas `t` and `t2` keep of `s`'s: the
stage's length and its first `k` octets, and the sections' length. -/
structure Kept (MI : responder.Memory M Z R B O S X) (k : Nat) (s : responder.Server M Z R B O S X)
    (t : S) (t2 : X) : Prop where
  stage : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
    ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length ∧
      st'.val.take k = st.val.take k
  sections : ∀ rs, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rs →
    ∃ rs', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok rs' ∧ rs'.length = rs.length

/-- `s'` is `s` with the stage and sections arenas `t` and `t2`, which keep
what `Kept` says. -/
structure KeepsAt (MI : responder.Memory M Z R B O S X) (k : Nat) (s s' : responder.Server M Z R B O S X)
    (t : S) (t2 : X) : Prop where
  eq : s' = { s with arenas := { s.arenas with stage := t, sections := t2 } }
  kept : Kept MI k s t t2

/-- The server `s'` is `s` with only the stage and sections arenas rewritten,
each of the same length, the stage's first `k` octets kept. -/
def Keeps (MI : responder.Memory M Z R B O S X) (k : Nat) (s s' : responder.Server M Z R B O S X) :
    Prop :=
  ∃ t t2, KeepsAt MI k s s' t t2

theorem Keeps.refl (MI : responder.Memory M Z R B O S X) (k : Nat) (s : responder.Server M Z R B O S X) :
    Keeps MI k s s :=
  ⟨s.arenas.stage, s.arenas.sections,
    { eq := rfl, kept := { stage := fun st h => ⟨st, h, rfl, rfl⟩, sections := fun rs h => ⟨rs, h, rfl⟩ } }⟩

/-- The stage's length and first `k` octets, kept by `Keeps`. -/
theorem Keeps.stage {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) :
    ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s'.arenas.stage = ok st' ∧
      st'.length = st.length ∧ st'.val.take k = st.val.take k := by
  obtain ⟨t, t2, at_⟩ := h
  rw [at_.eq]; exact at_.kept.stage st hst

/-- The sections' length, kept by `Keeps`. -/
theorem Keeps.sections {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') {rs : Slice fictionet_proto_dns.dns_message.Record}
    (hrs : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rs) :
    ∃ rs', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s'.arenas.sections = ok rs' ∧
      rs'.length = rs.length := by
  obtain ⟨t, t2, at_⟩ := h
  rw [at_.eq]; exact at_.kept.sections rs hrs

theorem Keeps.trans {MI : responder.Memory M Z R B O S X} {k : Nat} {s s1 s2 : responder.Server M Z R B O S X}
    (h1 : Keeps MI k s s1) (h2 : Keeps MI k s1 s2) : Keeps MI k s s2 := by
  obtain ⟨u, u2, at2⟩ := h2
  refine ⟨u, u2, { eq := ?_, kept := { stage := fun st h => ?_, sections := fun rs h => ?_ } }⟩
  · obtain ⟨t, t2, at1⟩ := h1
    rw [at2.eq, at1.eq]
  · obtain ⟨st', h', hl, ht⟩ := h1.stage h
    obtain ⟨st'', h'', hl', ht'⟩ := at2.kept.stage st' h'
    exact ⟨st'', h'', hl'.trans hl, ht'.trans ht⟩
  · obtain ⟨rs', h', hl⟩ := h1.sections h
    obtain ⟨rs'', h'', hl'⟩ := at2.kept.sections rs' h'
    exact ⟨rs'', h'', hl'.trans hl⟩

theorem Keeps.mono {MI : responder.Memory M Z R B O S X} {k k' : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') (hk : k' ≤ k) : Keeps MI k' s s' := by
  obtain ⟨t, t2, at_⟩ := h
  refine ⟨t, t2, { eq := at_.eq, kept := { stage := fun st hs => ?_, sections := at_.kept.sections } }⟩
  obtain ⟨st', h', hl, ht⟩ := at_.kept.stage st hs
  refine ⟨st', h', hl, ?_⟩
  have := congrArg (List.take k') ht
  simpa [List.take_take, Nat.min_eq_left hk] using this

theorem Keeps.frame {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') : DnsResponderBare.Frame MI s s' := by
  obtain ⟨t, t2, at_⟩ := h
  refine ⟨t, t2, s.scratch, { eq := at_.eq, stage := fun st h => ?_, sections := at_.kept.sections }⟩
  obtain ⟨st', h', hl, -⟩ := at_.kept.stage st h
  exact ⟨st', h', hl⟩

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
  obtain ⟨rs', h', hl'⟩ := h.sections hr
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
  any : rp'.any = rp.any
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
    any := rfl,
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
    any := h2.any.trans h1.any,
    room := (fun h => h2.room (h1.room h)) }

/-! ## The stage and the sections -/

theorem copied_take (x out : List U8) (fr dst i k : Nat) (hk : k ≤ dst) (hd : dst ≤ out.length) :
    (DnsEffect.Responder.Names.copied x out fr dst i).take k = out.take k := by
  unfold DnsEffect.Responder.Names.copied
  rw [List.append_assoc, List.take_append_of_le_length (by simp; omega)]
  simp [List.take_take, Nat.min_eq_left hk]

theorem slice_len_le (x : Slice U8) : x.length ≤ Usize.max := by
  have := x.property; simp only [Slice.length]; omega

/-- `Moves` from `Keeps`, for a reply whose question, OPT and record counts
are those of `rp` (by default, by `rfl`). -/
theorem Moves.ofKeeps {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} (h : Keeps MI k s s') (hk : k ≤ rp'.staged.val)
    (qname_len : rp'.qname_len = rp.qname_len := by rfl) (echo : rp'.echo = rp.echo := by rfl)
    (qtype : rp'.qtype = rp.qtype := by rfl) (qclass : rp'.qclass = rp.qclass := by rfl)
    (opt : rp'.opt = rp.opt := by rfl) (any : rp'.any = rp.any := by rfl)
    (counts : rp'.answers.val + rp'.authorities.val + rp'.glue.val + rp'.extra.val ≤
      rp.answers.val + rp.authorities.val + rp.glue.val + rp.extra.val := by exact le_refl _) :
    Moves MI k s rp s' rp' :=
  {
    keeps := h,
    staged := hk,
    qname_len := qname_len,
    echo := echo,
    qtype := qtype,
    qclass := qclass,
    opt := opt,
    any := any,
    room := h.room counts }

/-- `Moves` from `rp0`, for `rp` whose question and OPT are `rp0`'s and whose
room is `rp0`'s (by default, by `rfl`): `negative`'s RCODE, say. -/
theorem Moves.from {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    {rp0 rp rp' : responder.write.Reply} (h : Moves MI k s rp0 s' rp')
    (qname_len : rp0.qname_len = rp.qname_len := by rfl) (echo : rp0.echo = rp.echo := by rfl)
    (qtype : rp0.qtype = rp.qtype := by rfl) (qclass : rp0.qclass = rp.qclass := by rfl)
    (opt : rp0.opt = rp.opt := by rfl) (any : rp0.any = rp.any := by rfl)
    (room : Room MI s rp → Room MI s rp0 := by exact id) :
    Moves MI k s rp s' rp' :=
  {
    keeps := h.keeps,
    staged := h.staged,
    qname_len := h.qname_len.trans qname_len,
    echo := h.echo.trans echo,
    qtype := h.qtype.trans qtype,
    qclass := h.qclass.trans qclass,
    opt := h.opt.trans opt,
    any := h.any.trans any,
    room := fun r => h.room (room r) }

/-- `Moves` to `rp'`, whose question and OPT are `rp0`'s and whose room is
`rp0`'s (by default, by `rfl`): an RCODE or a staged length set after, say. -/
theorem Moves.to {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    {rp rp0 rp' : responder.write.Reply} (h : Moves MI k s rp s' rp0)
    (staged : k ≤ rp0.staged.val → k ≤ rp'.staged.val := by exact id)
    (qname_len : rp'.qname_len = rp0.qname_len := by rfl) (echo : rp'.echo = rp0.echo := by rfl)
    (qtype : rp'.qtype = rp0.qtype := by rfl) (qclass : rp'.qclass = rp0.qclass := by rfl)
    (opt : rp'.opt = rp0.opt := by rfl) (any : rp'.any = rp0.any := by rfl)
    (room : Room MI s' rp0 → Room MI s' rp' := by exact id) :
    Moves MI k s rp s' rp' :=
  {
    keeps := h.keeps,
    staged := staged h.staged,
    qname_len := qname_len.trans h.qname_len,
    echo := echo.trans h.echo,
    qtype := qtype.trans h.qtype,
    qclass := qclass.trans h.qclass,
    opt := opt.trans h.opt,
    any := any.trans h.any,
    room := fun r => room (h.room r) }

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
  obtain ⟨out0, back0, v⟩ := hlaw.stage s.arenas.stage
  rw [v.as_mut, ok.injEq, Prod.mk.injEq] at view
  obtain ⟨rfl, rfl⟩ := view
  have hc : out'.length = out0.length ∧ out'.val.take k = out0.val.take k ∧
      (b = true → dst.val + len.val ≤ out0.length) := by
    cases (DnsEffect.Responder.Names.copy_effect x fr len out0 dst b out').mp copy with
    | refused misfit => exact ⟨rfl, rfl, fun h => by cases h⟩
    | copied fitsX fitsOut written =>
      refine ⟨?_, ?_, fun _ => fitsOut⟩
      · simp only [Slice.length]; rw [written]
        exact DnsEffect.Responder.Names.copied_length _ _ _ _ _ fitsX fitsOut
      · rw [written]; exact copied_take _ _ _ _ _ _ hk (by simp only [Slice.length] at fitsOut; omega)
  refine ⟨⟨back0 out', s.arenas.sections,
    { eq := rfl, kept := { stage := fun st h => ?_, sections := fun rs h => ⟨rs, h, rfl⟩ } }⟩, hc.2.2, v.as_ref⟩
  rw [v.as_ref, ok.injEq] at h; subst h
  exact ⟨out', v.write_back out' hc.1, hc.1, hc.2.1⟩

/-- `stage` appends `len` octets at the octets staged, or changes nothing. -/
theorem stage_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (x : Slice U8) (fr len : Usize)
    (k : Nat) (hk : k ≤ rp.staged.val) (st : Slice U8)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage MI s rp x fr len = ok (o, s', rp')) :
    Moves MI k s rp s' rp' ∧ (∀ a, o = some a → a = rp.staged ∧ rp'.staged.val = a.val + len.val ∧
      a.val + len.val ≤ st.length) ∧ (o = none → rp' = rp) := by
  have run := (DnsEffect.Responder.Write.stage_effect MI s rp x fr len o s' rp').mp h
  match run with
  | .copied (i := i) (view := view) (copy := copy) (grown := grown) =>
    obtain ⟨hkeep, hfit, hr⟩ := copy_keeps MI hlaw s x fr len rp.staged k hk view copy
    rw [hst, ok.injEq] at hr; subst hr
    refine ⟨Moves.ofKeeps hkeep (by show k ≤ i.val; omega), fun a ha => ?_, fun ha => (by cases ha)⟩
    cases ha
    exact ⟨rfl, grown, hfit rfl⟩
  | .refused (view := view) (copy := copy) =>
    obtain ⟨hkeep, -, -⟩ := copy_keeps MI hlaw s x fr len rp.staged k hk view copy
    exact ⟨Moves.ofKeeps hkeep hk, fun a ha => (by cases ha), fun _ => rfl⟩


/-- The stage of `s` is `L` octets long. -/
def StageLen (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (L : Nat) : Prop :=
  ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → st.length = L

theorem Keeps.stageLen {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') {L : Nat} (hL : StageLen MI s L) (hlaw : DnsResponderArena.MemoryLawful MI) :
    StageLen MI s' L := by
  obtain ⟨st, _, v⟩ := hlaw.stage s.arenas.stage
  obtain ⟨st', h', hl, -⟩ := h.stage v.as_ref
  intro x hx
  rw [h', ok.injEq] at hx; subst hx
  rw [hl, hL st v.as_ref]

theorem Keeps.records_len {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') : s'.records_len = s.records_len := by
  obtain ⟨t, t2, at_⟩ := h; rw [at_.eq]

theorem Keeps.record {MI : responder.Memory M Z R B O S X} {k : Nat} {s s' : responder.Server M Z R B O S X}
    (h : Keeps MI k s s') (i : Usize) :
    responder.store.Server.record MI s' i = responder.store.Server.record MI s i := by
  obtain ⟨t, t2, at_⟩ := h
  exact DnsEffect.Responder.Store.record_same MI (by rw [at_.eq]) i

theorem from_residual_err {T : Type} {r : core.result.Result Never responder.resolve.Full}
    {r1 : core.result.Result T responder.resolve.Full}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame responder.resolve.Full) r = ok r1) : ∃ e, r1 = .Err e := by
  cases r with
  | Ok x => cases x
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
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
  obtain ⟨st, _, v⟩ := hlaw.stage s.arenas.stage
  have := stage_moves MI hlaw s rp x fr len k hk st v.as_ref h
  rw [hL st v.as_ref] at this; exact this


/-- `stage` refuses octets of `x` only when the stage has no room for them. -/
theorem stage_refused (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {x : Slice U8} {fr len : Usize} {size : Nat}
    (stage : StageLen MI s size) (inside : fr.val + len.val ≤ x.length)
    (run : responder.write.Server.stage MI s rp x fr len = ok (none, s', rp')) : size < rp.staged.val + len.val := by
  cases (DnsEffect.Responder.Write.stage_effect MI s rp x fr len none s' rp').mp run with
  | refused view copy =>
    have length := stage _ (copy_keeps MI hlaw s x fr len rp.staged 0 (Nat.zero_le _) view copy).2.2
    cases (DnsEffect.Responder.Names.copy_effect _ _ _ _ _ _ _).mp copy with
    | refused misfit => omega

/-- `stage_octets` appends `len` octets of the octets arena at the octets
staged, or changes nothing. -/
theorem stage_octets_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (fr len : Usize)
    (k : Nat) (hk : k ≤ rp.staged.val) (L : Nat) (hL : StageLen MI s L)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage_octets MI s rp fr len = ok (o, s', rp')) :
    Moves MI k s rp s' rp' ∧ (∀ a, o = some a → a = rp.staged ∧ rp'.staged.val = a.val + len.val ∧
      a.val + len.val ≤ L) ∧ (o = none → rp' = rp) := by
  have run := (DnsEffect.Responder.Write.stage_octets_effect MI s rp fr len o s' rp').mp h
  match run with
  | .copied (out := out) (i := i) (view := view) (copy := copy) (grown := grown) .. =>
    obtain ⟨hkeep, hfit, hr⟩ := copy_keeps MI hlaw s _ fr len rp.staged k hk view copy
    refine ⟨Moves.ofKeeps hkeep (by show k ≤ i.val; omega), fun a ha => ?_, fun ha => (by cases ha)⟩
    cases ha
    exact ⟨rfl, grown, by rw [← hL out hr]; exact hfit rfl⟩
  | .refused (view := view) (copy := copy) .. =>
    obtain ⟨hkeep, -, -⟩ := copy_keeps MI hlaw s _ fr len rp.staged k hk view copy
    exact ⟨Moves.ofKeeps hkeep hk, fun a ha => (by cases ha), fun _ => rfl⟩

/-- `stage_again`'s copy keeps the stage's length and its octets before
`at_`. -/
theorem again_copy_keeps {fr len at_ i : Usize} {out out' : Slice U8}
    (h : DnsEffect.Responder.Write.AgainCopy fr len at_ i out out') :
    out'.length = out.length ∧ out'.val.take at_.val = out.val.take at_.val := by
  match h with
  | .done .. => exact ⟨rfl, rfl⟩
  | .step (inside := inside) (write := write) (rest := rest) .. =>
    obtain ⟨hl, ht⟩ := again_copy_keeps rest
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
  obtain ⟨out0, back0, v⟩ := hlaw.stage s.arenas.stage
  have run := (DnsEffect.Responder.Write.stage_again_effect MI s rp fr len o s' rp').mp h
  match run with
  | .copied (out' := out') (i := i) (view := view) (room := room) (copy := copy) (grown := grown) .. =>
    rw [v.as_mut, ok.injEq, Prod.mk.injEq] at view
    obtain ⟨rfl, rfl⟩ := view
    obtain ⟨hl1, ht1⟩ := again_copy_keeps copy
    have hkeep : Keeps MI k s { s with arenas := { s.arenas with stage := back0 out' } } := by
      refine ⟨back0 out', s.arenas.sections,
        { eq := rfl, kept := { stage := fun st h' => ?_, sections := fun rs h => ⟨rs, h, rfl⟩ } }⟩
      rw [v.as_ref, ok.injEq] at h'; subst h'
      refine ⟨out', v.write_back out' hl1, hl1, ?_⟩
      have := congrArg (List.take k) ht1
      simpa [List.take_take, Nat.min_eq_left hk] using this
    refine ⟨{ Moves.ofKeeps hkeep (by show k ≤ i.val; omega) with room := id }, fun a ha => ?_,
      fun ha => (by cases ha)⟩
    cases ha
    exact ⟨rfl, grown, by rw [← hL out0 v.as_ref]; omega⟩
  | .refused (view := view) .. =>
    rw [v.as_mut, ok.injEq, Prod.mk.injEq] at view
    obtain ⟨rfl, rfl⟩ := view
    have hkeep : Keeps MI k s { s with arenas := { s.arenas with stage := back0 out0 } } :=
      ⟨back0 out0, s.arenas.sections,
        { eq := rfl,
          kept := {
            stage := fun st h' => by
              rw [v.as_ref, ok.injEq] at h'; subst h'; exact ⟨out0, v.write_back out0 rfl, rfl, rfl⟩,
            sections := fun rs h => ⟨rs, h, rfl⟩ } }⟩
    exact ⟨{ Moves.ofKeeps hkeep hk with room := id }, fun a ha => (by cases ha), fun _ => rfl⟩

/-- `stage_again` refuses staged octets only when the stage has no room for them. -/
theorem stage_again_refused (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {fr len : Usize} {size : Nat}
    (stage : StageLen MI s size) (inside : fr.val + len.val ≤ rp.staged.val)
    (run : responder.write.Server.stage_again MI s rp fr len = ok (none, s', rp')) : size < rp.staged.val + len.val := by
  obtain ⟨out, _, lawful⟩ := hlaw.stage s.arenas.stage
  cases (DnsEffect.Responder.Write.stage_again_effect MI s rp fr len none s' rp').mp run with
  | refused view _ _ tooLong =>
    have := stage out lawful.as_ref
    have := DnsEffect.Lib.ok_inj (lawful.as_mut.symm.trans view)
    grind

/-- `put` rewrites one row of the sections arena, or nothing. -/
theorem put_keeps (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (n : Usize) (rec : fictionet_proto_dns.dns_message.Record) (k : Nat)
    {b : Bool} {s' : responder.Server M Z R B O S X}
    (h : responder.write.Server.put MI s n rec = ok (b, s')) : Keeps MI k s s' := by
  obtain ⟨rows0, back0, v⟩ := hlaw.sections s.arenas.sections
  cases (DnsEffect.Responder.Write.put_effect MI s n rec b s').mp h with
  | outside view out =>
    rw [v.as_mut, ok.injEq, Prod.mk.injEq] at view
    obtain ⟨rfl, rfl⟩ := view
    exact ⟨s.arenas.stage, back0 rows0,
      { eq := rfl,
        kept := {
          stage := fun st h => ⟨st, h, rfl, rfl⟩,
          sections := fun rs h => by rw [v.as_ref, ok.injEq] at h; subst h; exact ⟨_, v.write_back _ rfl, rfl⟩ } }⟩
  | stored view inside =>
    rw [v.as_mut, ok.injEq, Prod.mk.injEq] at view
    obtain ⟨rfl, rfl⟩ := view
    exact ⟨s.arenas.stage, back0 (rows0.set n rec),
      { eq := rfl,
        kept := {
          stage := fun st h => ⟨st, h, rfl, rfl⟩,
          sections := fun rs h => by
            rw [v.as_ref, ok.injEq] at h; subst h
            exact ⟨rows0.set n rec, v.write_back _ (by simp [Slice.set, Slice.setAtNat, Slice.length]),
              by simp [Slice.set, Slice.setAtNat, Slice.length]⟩ } }⟩

/-- `push` puts one row in a section, or nothing. -/
theorem push_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (part : responder.resolve.Part)
    (rec : fictionet_proto_dns.dns_message.Record) (k : Nat) (hk : k ≤ rp.staged.val)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.push MI s rp part rec = ok (r, s', rp')) : Moves MI k s rp s' rp' := by
  have run := (DnsEffect.Responder.Resolve.push_effect s rp part rec r s' rp').mp h
  match run with
  | .full .. => exact Moves.refl MI s rp hk
  | .refused (put := put) .. =>
    have hkp := put_keeps MI hlaw s _ rec k put
    exact Moves.ofKeeps hkp hk
  | .pushed (rows := rows) (n := n) (view := view) (room := room) (put := put) (grown := grown) .. =>
    have hkp := put_keeps MI hlaw s n rec k put
    -- the guard: the records, one more, and the OPT row's place fit
    have hneed : rp.answers.val + rp.authorities.val + rp.glue.val + rp.extra.val + 2 ≤ rows.length := by
      have := DnsEffect.Responder.Resolve.optRow_le rp
      simp only [DnsEffect.Responder.Resolve.needed] at room
      omega
    have hroom : Room MI s rp → Room MI s' rp' := by
      intro _
      obtain ⟨rs', h', hl'⟩ := hkp.sections view
      refine ⟨rs', h', ?_⟩
      cases grown <;> dsimp only <;> omega
    cases grown <;> exact { Moves.ofKeeps hkp hk with room := hroom }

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
  have run := (DnsEffect.Responder.Resolve.add_effect MI s rp part i owner r s' rp').mp h
  match run with
  | .noOwner (named := named) .. => exact ⟨named_moves MI hlaw k L hk hL named, fun _ _ d hd => by cases hd⟩
  | .noData (named := named) (stage := stage) .. =>
    have hm1 := named_moves MI hlaw k L hk hL named
    have hm2 := (stage_octets_moves MI hlaw _ _ _ _ k hm1.staged L (hm1.keeps.stageLen hL hlaw) stage).1
    exact ⟨hm1.trans hm2, fun _ _ d hd => by cases hd⟩
  | .pushed (s2 := s2) (reply2 := rp2) (data := data) (rec := rec) (r := r0) (read := read) (named := named) (stage := stage)
      (push := push) .. =>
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
  have run := (DnsEffect.Responder.Resolve.negative_effect MI s rp z rcode r s' rp').mp h
  match run with
  | .full (add := add) .. => exact (add_moves MI hlaw s { rp with rcode := rcode } _ _ _ k hk L hL add).1.from
  | .added (add := add) (put := put) .. =>
    have hm1 : Moves MI k s rp _ _ := (add_moves MI hlaw s { rp with rcode := rcode } _ _ _ k hk L hL add).1.from
    exact hm1.trans (Moves.ofKeeps (put_keeps MI hlaw _ _ _ k put) hm1.staged)

theorem add_one_val {i j : Usize} (h : i + 1#usize = ok j) : j.val = i.val + 1 := by
  have := DnsResponderStore.add_val h; simpa using this

theorem lt_false {a b : Usize} (h : b.val ≤ a.val) : ¬ a < b := by scalar_tac

/-- The walk of `addresses_of` adds address rows, or ends with `Full`. -/
theorem addresses_of_walk_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) {t first stop : Usize} {six : Bool} {cls : U16} {part : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {i : Usize}
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.AddressesOf.Walk MI t six cls part first stop s rp i r s' rp') :
    k ≤ rp.staged.val → StageLen MI s L → Moves MI k s rp s' rp' := by
  match w with
  | .done .. => intro hk _; exact Moves.refl MI _ _ hk
  | .pass (rest := rest) .. => exact addresses_of_walk_moves MI hlaw k L rest
  | .present (rest := rest) .. => exact addresses_of_walk_moves MI hlaw k L rest
  | .added (add := add) (rest := rest) .. =>
    intro hk hL
    have hm1 := (add_moves MI hlaw _ _ _ _ _ k hk L hL add).1
    exact hm1.trans (addresses_of_walk_moves MI hlaw k L rest hm1.staged (hm1.keeps.stageLen hL hlaw))
  | .full (add := add) .. => intro hk hL; exact (add_moves MI hlaw _ _ _ _ _ k hk L hL add).1

/-- `addresses_of` adds address rows, or ends with `Full`. -/
theorem addresses_of_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (t : Usize) (six : Bool)
    (cls : U16) (glue : Bool) (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    Moves MI k s rp s' rp' :=
  addresses_of_walk_moves MI hlaw k L
    (DnsEffect.Responder.Resolve.addresses_of_walk MI s rp t six cls glue r s' rp' h).choose_spec.choose_spec.choose_spec hk hL

/-- The walk of `addresses` adds the addresses of the targets of its rows. -/
theorem addresses_walk_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) {start stop : Usize} {pick : responder.resolve.Pick}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {n : Usize}
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (w : DnsEffect.Responder.Resolve.Addresses.Walk MI start stop pick s rp n r s' rp') :
    k ≤ rp.staged.val → StageLen MI s L → Moves MI k s rp s' rp' := by
  match w with
  | .done .. => intro hk _; exact Moves.refl MI _ _ hk
  | .noTarget (rest := rest) .. => exact addresses_walk_moves MI hlaw k L rest
  | .notTaken (rest := rest) .. => exact addresses_walk_moves MI hlaw k L rest
  | .taken (addrs := addrs) (rest := rest) .. =>
    intro hk hL
    have hm1 := addresses_of_moves MI hlaw k L _ _ _ _ _ _ hk hL addrs
    exact hm1.trans (addresses_walk_moves MI hlaw k L rest hm1.staged (hm1.keeps.stageLen hL hlaw))
  | .full (addrs := addrs) .. => intro hk hL; exact addresses_of_moves MI hlaw k L _ _ _ _ _ _ hk hL addrs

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
  match w with
  | .pass (rest := rest) .. => exact referral_walk_moves MI hlaw k L rest
  | .added (add := add) (rest := rest) .. =>
    intro hk hL
    have hm1 := (add_moves MI hlaw _ _ _ _ _ k hk L hL add).1
    exact hm1.trans (referral_walk_moves MI hlaw k L rest hm1.staged (hm1.keeps.stageLen hL hlaw))
  | .full (add := add) .. => intro hk hL; exact (add_moves MI hlaw _ _ _ _ _ k hk L hL add).1
  | .glueFull (glue := glue) .. => intro hk hL; exact addresses_moves MI hlaw k L _ _ _ _ _ hk hL glue
  | .tail (glue := glue) (others := others) .. =>
    intro hk hL
    have hm1 := addresses_moves MI hlaw k L _ _ _ _ _ hk hL glue
    exact hm1.trans (addresses_moves MI hlaw k L _ _ _ _ _ hm1.staged (hm1.keeps.stageLen hL hlaw) others)

theorem referral_moves (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (k L : Nat) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (z cut : Usize)
    (hk : k ≤ rp.staged.val) (hL : StageLen MI s L) {r s' rp'}
    (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) : Moves MI k s rp s' rp' := by
  cases (DnsEffect.Responder.Resolve.referral_effect MI s rp z cut r s' rp').mp h with
  | mk read walk => exact (referral_walk_moves MI hlaw k L walk hk hL).from

end DnsResponderLookupFrame
