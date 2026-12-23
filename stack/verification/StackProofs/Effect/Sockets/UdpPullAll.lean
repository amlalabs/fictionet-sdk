import StackProofs.Top.Glue.SocketUdpNotes
import FictionetStack.Groups.sockets_udp_UdpSockets_pull_all
import FictionetStack.Groups.sockets_upper_SocketSet_pull_transports
import UdpLayer.Effect.Unsendable

/-! `UdpSockets.pull_all`, the one place proofs read it and its loops: `pull_single` with one Rust loop, which
the translation gives five times, and `pull_heads` with one. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_udp
open sockets.udp.UdpSockets

set_option autoImplicit false

namespace StackEffect

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSet" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- The pulls of `pull_all` from one set to the next, with whether one handed something up before them and
whether one did in the end. They stop at a pull that hands nothing up. With several rows it must also have
left the turn where it was. -/
inductive UdpTaken (udp : sockets.UdpMemory UM UE U P Rows Addr) (now : U64) (single : Bool) :
    Bool → UdpSet → Bool → UdpSet → Prop
  | last {had s b} (once : pull_once udp s now = ok (false, b)) (stop : single = true ∨ b.udp.turn = s.udp.turn) :
      UdpTaken udp now single had s had b
  | up {had s mid handed b} (once : pull_once udp s now = ok (true, mid))
      (rest : UdpTaken udp now single true mid handed b) : UdpTaken udp now single had s handed b
  | passed {had s mid handed b} (once : pull_once udp s now = ok (false, mid)) (several : single = false)
      (moved : mid.udp.turn ≠ s.udp.turn) (rest : UdpTaken udp now single had mid handed b) :
      UdpTaken udp now single had s handed b

/-- One row whose first entry may go, with no report owed and no row deferred. -/
structure UdpPullAllFast (mem : memory.Memory UM U P Rows Addr) (u : UdpState) : Prop where
  one : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok 1#usize
  free : u.send_error = none
  clear : u.deferred_at = core.num.U64.MAX
  head : ∃ sock m, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows 0#usize = ok (some sock) ∧
    Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx =
        ok (some m) ∧
    Udp.queued_is_sendable mem u m = ok true

/-- The first row and its first entry can be read. -/
def UdpFirstReads (mem : memory.Memory UM U P Rows Addr) (u : UdpState) : Prop :=
  ∃ slot, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows 0#usize = ok slot ∧
    ∀ sock, slot = some sock → ∃ head,
      Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok head ∧
      ∀ m, head = some m → ∃ b, Udp.queued_is_sendable mem u m = ok b

namespace UdpTaken

variable {now : U64} {single had handed : Bool} {s mid b : sockets.udp.UdpSockets UM UE U P Rows Addr}

/-- Something was handed up, once it was. -/
theorem kept (run : UdpTaken udp now single true s handed b) : handed = true := by
  suffices all : ∀ had, UdpTaken udp now single had s handed b → had = true → handed = true from all _ run rfl
  clear run
  intro had run start
  induction run with
  | last _ _ => exact start
  | up _ _ ih => exact ih rfl
  | passed _ _ _ _ ih => exact ih start

/-- The pulls start and stop the same with something handed up before. -/
theorem told (run : UdpTaken udp now single had s handed b) (more : Bool) :
    UdpTaken udp now single (had || more) s (handed || more) b := by
  induction run with
  | last once stop => exact .last once stop
  | up once rest ih => exact .up once (by have := rest.kept; subst this; exact rest)
  | passed once several moved _ ih => exact .passed once several moved ih

/-- The last pull hands nothing up. -/
theorem ends (run : UdpTaken udp now single had s handed b) :
    ∃ last, pull_once udp last now = ok (false, b) := by
  induction run with
  | last once _ => exact ⟨_, once⟩
  | up _ _ ih => exact ih
  | passed _ _ _ _ ih => exact ih

/-- With one row, a pull that hands nothing up is the only one. -/
theorem of_idle (run : UdpTaken udp now true had s handed b) (once : pull_once udp s now = ok (false, mid)) :
    handed = had ∧ b = mid := by
  cases run with
  | last again _ => exact ⟨rfl, (Library.ok_pair_inj (again.symm.trans once)).2⟩
  | up again _ => cases (Library.ok_pair_inj (again.symm.trans once)).1
  | passed _ several _ _ => cases several

end UdpTaken

variable {now : U64} {had handed : Bool} {s b : sockets.udp.UdpSockets UM UE U P Rows Addr}

/-- One of the five copies of the loop of `pull_single`. -/
local macro "single_loop_taken" copy:ident rule:ident : tactic => `(tactic| (
  constructor
  · suffices all : ∀ s had out, $copy udp s now had = ok out → UdpTaken udp now true had s out.1 out.2 from
      all s had (handed, b)
    refine ($rule udp now (motive := fun loop => ∀ s had out, loop s had = ok out →
      UdpTaken udp now true had s out.1 out.2) (Loop.answers_admissible2 _) ?_)
    intro loop ih s had out run
    obtain ⟨⟨some_, mid⟩, once, run⟩ := Library.bind_ok_inv run
    cases some_ with
    | true => exact .up once (ih mid true out run)
    | false => cases Library.ok_inj run; exact .last once (.inl rfl)
  · generalize one : true = single
    intro run
    induction run with
    | last once _ =>
      rw [$copy:ident]
      simp only [once, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    | up once _ ih =>
      rw [$copy:ident]
      simp only [once, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
      exact ih
    | passed _ several _ _ _ => rw [← one] at several; cases several))

private theorem loop0_iff : pull_single_loop0 udp s now had = ok (handed, b) ↔ UdpTaken udp now true had s handed b := by
  single_loop_taken pull_single_loop0 pull_single_loop0.fixpoint_induct
private theorem loop1_iff : pull_single_loop1 udp s now had = ok (handed, b) ↔ UdpTaken udp now true had s handed b := by
  single_loop_taken pull_single_loop1 pull_single_loop1.fixpoint_induct
private theorem loop2_iff : pull_single_loop2 udp s now had = ok (handed, b) ↔ UdpTaken udp now true had s handed b := by
  single_loop_taken pull_single_loop2 pull_single_loop2.fixpoint_induct
private theorem loop3_iff : pull_single_loop3 udp s now had = ok (handed, b) ↔ UdpTaken udp now true had s handed b := by
  single_loop_taken pull_single_loop3 pull_single_loop3.fixpoint_induct
private theorem loop4_iff : pull_single_loop4 udp s now had = ok (handed, b) ↔ UdpTaken udp now true had s handed b := by
  single_loop_taken pull_single_loop4 pull_single_loop4.fixpoint_induct

/-- What `pull_heads` makes of its loop: the set field by field, and last whether something was handed up. -/
private abbrev headsOut (out : U32 × Rows × Usize × Usize × U32 × U128 × Addr × Usize × Usize ×
    Option fictionet_interface_datagrams.SendRefusal × Usize × Array U8 32#usize × U64 × U64 ×
    BootstrapMode UM × Option fictionet_interface_datagrams.TooBig × memory.Config × UE × Usize × Usize × Usize ×
    Usize × Usize × Bool) : Bool × UdpSet :=
  let (places, rows, turn, chosen, source4, source6, addresses, size4_max, size6_max, send_error, send_error_at,
    ephemeral_key, ephemeral_binds, deferred_at, bootstrap, too_big, config, entries, count, queue_entries, queue_bytes,
    payload4_max, payload6_max, handed) := out
  (handed, { set := places, entries, count, queue_entries, queue_bytes, payload4_max, payload6_max,
             udp := { rows, turn, chosen, source4, source6, addresses, size4_max, size6_max, send_error, send_error_at,
                      ephemeral_key, ephemeral_binds, deferred_at, bootstrap, too_big, config } })

private theorem heads_iff : pull_heads udp s now = ok (handed, b) ↔ UdpTaken udp now false false s handed b := by
  have eq : pull_heads udp s now = (do let out ← pull_heads_loop udp s now false; ok (headsOut out)) := rfl
  rw [eq]
  constructor
  · intro run
    obtain ⟨out, ran, run⟩ := Library.bind_ok_inv run
    suffices all : ∀ s had out, pull_heads_loop udp s now had = ok out →
        UdpTaken udp now false had s (headsOut out).1 (headsOut out).2 by
      have := all s false out ran
      rwa [Library.ok_inj run] at this
    apply pull_heads_loop.fixpoint_induct udp now (motive := fun loop => ∀ s had out, loop s had = ok out →
      UdpTaken udp now false had s (headsOut out).1 (headsOut out).2) (Loop.answers_admissible2 _)
    intro loop ih s had out run
    obtain ⟨⟨some_, mid⟩, once, run⟩ := Library.bind_ok_inv run
    cases some_ with
    | true => exact .up once (ih mid true out run)
    | false =>
      change (if mid.udp.turn = s.udp.turn then _ else _) = ok out at run
      split at run
      · rename_i stays; cases Library.ok_inj run; exact .last once (.inr stays)
      · rename_i moved; exact .passed once rfl moved (ih mid had out run)
  · suffices all : ∀ single had, UdpTaken udp now single had s handed b → single = false →
        ∃ out, pull_heads_loop udp s now had = ok out ∧ headsOut out = (handed, b) by
      intro run
      obtain ⟨out, ran, same⟩ := all _ _ run rfl
      rw [ran, Std.bind_ok, same]
    clear eq
    intro single had run several
    induction run with
    | last once stop =>
      rw [pull_heads_loop]
      simp only [once, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_left (stop.resolve_left (by simp [several]))]
      exact ⟨_, rfl, rfl⟩
    | up once _ ih =>
      rw [pull_heads_loop]
      simp only [once, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
      exact ih
    | passed once _ moved _ ih =>
      rw [pull_heads_loop]
      simp only [once, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, moved]
      exact ih

/-- UDP pulls nothing and stays as it is on the fast case. -/
theorem UdpPullAllFast.idle {s : UdpSet} (fast : UdpPullAllFast udp.fictionet_layer_udpmemoryMemoryInst s.udp) :
    pull_once udp s now = ok (false, s) := by
  obtain ⟨one, free, clear, sock, m, row, front, sendable⟩ := fast
  exact StackGlue.pull_once_unnoted s
    (UdpLayerSim.pull_sendable_single _ s.udp now sock m one row front free clear sendable) rfl

private theorem single_taken (one : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      s.udp.rows = ok 1#usize) (run : pull_single udp s now = ok (handed, b)) : UdpTaken udp now true false s handed b := by
  unfold pull_single at run
  cases owed : s.udp.send_error with
  | some _ =>
    simp only [owed, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at run
    exact loop4_iff.mp run
  | none =>
    simp only [owed, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at run
    by_cases clear : s.udp.deferred_at = core.num.U64.MAX
    · simp only [clear, ↓reduceIte] at run
      obtain ⟨slot, row, run⟩ := Library.bind_ok_inv run
      cases slot with
      | none => exact loop0_iff.mp run
      | some sock =>
        obtain ⟨head, front, run⟩ := Library.bind_ok_inv run
        cases head with
        | none => exact loop1_iff.mp run
        | some m =>
          obtain ⟨ready, sendable, run⟩ := Library.bind_ok_inv run
          cases ready with
          | true =>
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            exact .last (UdpPullAllFast.idle ⟨one, owed, clear, sock, m, row, front, sendable⟩) (.inl rfl)
          | false => exact loop2_iff.mp run
    · simp only [clear, ↓reduceIte] at run
      exact loop3_iff.mp run

private theorem single_of_taken
    (one : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count s.udp.rows =
      ok 1#usize) (reads : UdpFirstReads udp.fictionet_layer_udpmemoryMemoryInst s.udp)
    (run : UdpTaken udp now true false s handed b) : pull_single udp s now = ok (handed, b) := by
  obtain ⟨slot, row, reads⟩ := reads
  unfold pull_single
  cases owed : s.udp.send_error with
  | some _ =>
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, loop4_iff.mpr run]
  | none =>
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
    by_cases clear : s.udp.deferred_at = core.num.U64.MAX
    · simp only [clear, ↓reduceIte, row, Std.bind_ok]
      cases slot with
      | none => exact loop0_iff.mpr run
      | some sock =>
        obtain ⟨head, front, reads⟩ := reads sock rfl
        simp only [front, Std.bind_ok]
        cases head with
        | none => exact loop1_iff.mpr run
        | some m =>
          obtain ⟨ready, sendable⟩ := reads m rfl
          simp only [sendable, Std.bind_ok]
          cases ready with
          | true =>
            obtain ⟨rfl, rfl⟩ := run.of_idle (UdpPullAllFast.idle ⟨one, owed, clear, sock, m, row, front, sendable⟩)
            rfl
          | false => exact loop2_iff.mpr run
    · simp only [clear, ↓reduceIte]
      exact loop3_iff.mpr run

/-- `pull_all` that returns made these pulls. On the fast case native code leaves the one pull out, since it
would hand nothing up and change nothing. -/
theorem udpSockets_pull_all_taken (run : pull_all udp s now = ok (handed, b)) :
    ∃ rows, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count s.udp.rows = ok rows ∧
      UdpTaken udp now (decide (rows = 1#usize)) false s handed b := by
  unfold pull_all at run
  obtain ⟨rows, count, run⟩ := Library.bind_ok_inv run
  refine ⟨rows, count, ?_⟩
  split at run
  · rename_i one; subst one; exact single_taken count run
  · rename_i several; rw [decide_eq_false several]; exact heads_iff.mp run

/-- The other direction, where the first row and its first entry can be read if there is one row. -/
theorem udpSockets_pull_all_of_taken {rows : Usize}
    (count : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count s.udp.rows = ok rows)
    (reads : rows = 1#usize → UdpFirstReads udp.fictionet_layer_udpmemoryMemoryInst s.udp)
    (run : UdpTaken udp now (decide (rows = 1#usize)) false s handed b) : pull_all udp s now = ok (handed, b) := by
  have read : sockets.udp.UdpSockets.rows udp s = ok rows := count
  unfold pull_all
  rw [read, Std.bind_ok]
  split
  · rename_i one; subst one; exact single_of_taken count (reads rfl) run
  · rename_i several; rw [decide_eq_false several] at run; exact heads_iff.mpr run

/-- With several rows `pull_all` makes these pulls and reads nothing before them. -/
theorem udpSockets_pull_all_several {rows : Usize}
    (count : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count s.udp.rows = ok rows)
    (several : rows ≠ 1#usize) :
    pull_all udp s now = ok (handed, b) ↔ UdpTaken udp now false false s handed b := by
  have read : sockets.udp.UdpSockets.rows udp s = ok rows := count
  unfold pull_all
  rw [read, Std.bind_ok, ite_eq_right several, heads_iff]

/-- On the fast case `pull_all` returns and writes nothing. -/
theorem udpSockets_pull_all_fast (fast : UdpPullAllFast udp.fictionet_layer_udpmemoryMemoryInst s.udp) :
    pull_all udp s now = ok (false, s) := by
  obtain ⟨sock, m, row, front, sendable⟩ := fast.head
  refine udpSockets_pull_all_of_taken fast.one (fun _ => ⟨_, row, ?_⟩) (.last fast.idle (.inl (by simp)))
  rintro _ ⟨⟩
  refine ⟨_, front, ?_⟩
  rintro _ ⟨⟩
  exact ⟨_, sendable⟩

/-- The UDP half of `pull_transports`: the sockets take what `pull_all` left, and are marked if it handed
something up. -/
theorem pull_transports_udp {TM TE B G C O : Type} {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {ts : sockets.tcp.TcpSockets TM TE B G C O} {quiet : Bool}
    (run : (do
      let (handed, us) ← pull_all udp ss.udp now
      if handed then ok { ss with tcp := ts, udp := us, arrived_changed := true, udp_quiet := quiet }
      else ok { ss with tcp := ts, udp := us, udp_quiet := quiet }) = ok after) :
    ∃ handed us, pull_all udp ss.udp now = ok (handed, us) ∧ after =
      { ss with tcp := ts, udp := us, arrived_changed := handed || ss.arrived_changed, udp_quiet := quiet } := by
  obtain ⟨⟨handed, us⟩, pulled, run⟩ := Library.bind_ok_inv run
  refine ⟨handed, us, pulled, ?_⟩
  cases handed <;> exact (Library.ok_inj run).symm

#print axioms udpSockets_pull_all_taken
#print axioms pull_transports_udp
#print axioms udpSockets_pull_all_of_taken

end StackEffect
