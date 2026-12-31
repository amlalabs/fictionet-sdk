import Library
import FictionetLayerTcp
import TcpLayer.Effect.User.OpenPassiveRefusal
import TcpLayer.Effect.Tcp.HasMemory

/-! # `Tcp::host_open_passive`, the one place proofs read it

A passive OPEN on row `at_` reads only that row and the host's own fields
(generation, owed ring): never another row, so several rows may listen on
one port and address. `host_open_passive_effect` states a run as
`Opened`, one constructor per outcome: no row, or one
without memory; the row's own refusal; a row
not reusable; the row gone after the flush; and the row's `open_passive`
accepting (a name) or refusing.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.host_open_passive_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (row : Std.Usize) (local_port : Std.U16)
  (bound : fictionet_interface_streams.tcp.TcpBound) :
    fictionet_layer_tcp.Tcp.host_open_passive memoryMemoryInst self row local_port bound =
      ((do
      let b ← bound_of bound
      let b1 ← Tcp.has_memory memoryMemoryInst self row
      if b1
      then
        let o ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
            self.rows row
        match o with
        | none =>
          let b2 ← Tcp.row_reusable memoryMemoryInst self row
          if b2
          then
            let self1 ← Tcp.flush_row_reset memoryMemoryInst self row
            let generation ← self1.generation + 1#u64
            let (o1, row_mut_back) ←
              memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
                self1.rows row
            match o1 with
            | none =>
              let t := row_mut_back none
              ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                fictionet_interface_streams.tcp.TcpError.InsufficientResources,
                { self1 with rows := t })
            | some conn =>
              let (r, conn1) ←
                user.Conn.open_passive
                  memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                  memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst conn
                  local_port b generation
              match r with
              | core.result.Result.Ok _ =>
                let t := row_mut_back (some conn1)
                ok (fictionet_interface_streams.tcp.TcpHostAnswer.Named
                  { row, generation }, { self1 with rows := t, generation })
              | core.result.Result.Err e =>
                let te ← tcp_error_of e
                let t := row_mut_back (some conn1)
                ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused te,
                  { self1 with rows := t })
          else
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
              fictionet_interface_streams.tcp.TcpError.InsufficientResources, self)
        | some conn =>
          let o1 ← user.Conn.open_passive_refusal conn
          match o1 with
          | none =>
            let b2 ← Tcp.row_reusable memoryMemoryInst self row
            if b2
            then
              let self1 ← Tcp.flush_row_reset memoryMemoryInst self row
              let generation ← self1.generation + 1#u64
              let (o2, row_mut_back) ←
                memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
                  self1.rows row
              match o2 with
              | none =>
                let t := row_mut_back none
                ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                  fictionet_interface_streams.tcp.TcpError.InsufficientResources,
                  { self1 with rows := t })
              | some conn1 =>
                let (r, conn2) ←
                  user.Conn.open_passive
                    memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                    memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                    memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst conn1
                    local_port b generation
                match r with
                | core.result.Result.Ok _ =>
                  let t := row_mut_back (some conn2)
                  ok (fictionet_interface_streams.tcp.TcpHostAnswer.Named
                    { row, generation }, { self1 with rows := t, generation })
                | core.result.Result.Err e =>
                  let te ← tcp_error_of e
                  let t := row_mut_back (some conn2)
                  ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused te,
                    { self1 with rows := t })
            else
              ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                fictionet_interface_streams.tcp.TcpError.InsufficientResources,
                self)
          | some e =>
            let te ← tcp_error_of e
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused te, self)
      else
        ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
          fictionet_interface_streams.tcp.TcpError.InsufficientResources, self)
      ) : Result (fictionet_interface_streams.tcp.TcpHostAnswer × (Tcp M
    Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect

namespace TcpLayerHostOpenPassive

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem bound_of_ok (bound : fictionet_interface_streams.tcp.TcpBound) :
    ∃ b, bound_of bound = ok b := by
  cases bound <;> exact ⟨_, rfl⟩

/-- A passive OPEN's refusal from the row itself: none in CLOSED, "remote
socket unspecified" in LISTEN, "connection already exists" otherwise. -/
theorem open_passive_refusal_eq {B E : Type} (c : conn.Conn B E) :
    user.Conn.open_passive_refusal c = ok (match c.incarnation.state with
      | .Closed => none
      | .Listen => some .RemoteSocketUnspecified
      | _ => some .ConnectionAlreadyExists) := by
  simp only [TcpEffect.open_passive_refusal_eq, TcpEffect.openPassiveRefusal]
  cases c.incarnation.state <;> rfl

/-- What a passive OPEN on row `at_` with local port `port` and address
`bound` answers, and the host after it. -/
inductive Opened (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (port : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) :
    fictionet_interface_streams.tcp.TcpHostAnswer → Tcp M Bf Rn Rw Ow → Prop
  | unfilled (memory : Tcp.has_memory mem s at_ = ok false) :
      Opened s at_ port bound (.Refused .InsufficientResources) s
  | refused {c : conn.Conn Bf Rn} {e : user.CallError}
      {te : fictionet_interface_streams.tcp.TcpError}
      (memory : Tcp.has_memory mem s at_ = ok true)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some c))
      (refusal : user.Conn.open_passive_refusal c = ok (some e))
      (error : tcp_error_of e = ok te) :
      Opened s at_ port bound (.Refused te) s
  | busy {c : conn.Conn Bf Rn}
      (memory : Tcp.has_memory mem s at_ = ok true)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some c))
      (noRefusal : user.Conn.open_passive_refusal c = ok none)
      (notReusable : Tcp.row_reusable mem s at_ = ok false) :
      Opened s at_ port bound (.Refused .InsufficientResources) s
  | gone {c : conn.Conn Bf Rn} {s1 : Tcp M Bf Rn Rw Ow} {g : U64}
      {back : Option (conn.Conn Bf Rn) → Rw}
      (memory : Tcp.has_memory mem s at_ = ok true)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some c))
      (noRefusal : user.Conn.open_passive_refusal c = ok none)
      (reusable : Tcp.row_reusable mem s at_ = ok true)
      (flush : Tcp.flush_row_reset mem s at_ = ok s1)
      (next : s1.generation + 1#u64 = ok g)
      (slot1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_ =
        ok (none, back)) :
      Opened s at_ port bound (.Refused .InsufficientResources) { s1 with rows := back none }
  | opened {c c1 c2 : conn.Conn Bf Rn} {s1 : Tcp M Bf Rn Rw Ow} {g : U64}
      {back : Option (conn.Conn Bf Rn) → Rw} {b : conn.Bound} {u : Unit}
      (memory : Tcp.has_memory mem s at_ = ok true)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some c))
      (noRefusal : user.Conn.open_passive_refusal c = ok none)
      (reusable : Tcp.row_reusable mem s at_ = ok true)
      (flush : Tcp.flush_row_reset mem s at_ = ok s1)
      (next : s1.generation + 1#u64 = ok g)
      (slot1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_ =
        ok (some c1, back))
      (readBound : bound_of bound = ok b)
      (run : user.Conn.open_passive mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c1 port b g = ok (.Ok u, c2)) :
      Opened s at_ port bound (.Named { row := at_, generation := g })
        { s1 with rows := back (some c2), generation := g }
  | failed {c c1 c2 : conn.Conn Bf Rn} {s1 : Tcp M Bf Rn Rw Ow} {g : U64}
      {back : Option (conn.Conn Bf Rn) → Rw} {b : conn.Bound} {e : user.CallError}
      {te : fictionet_interface_streams.tcp.TcpError}
      (memory : Tcp.has_memory mem s at_ = ok true)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some c))
      (noRefusal : user.Conn.open_passive_refusal c = ok none)
      (reusable : Tcp.row_reusable mem s at_ = ok true)
      (flush : Tcp.flush_row_reset mem s at_ = ok s1)
      (next : s1.generation + 1#u64 = ok g)
      (slot1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_ =
        ok (some c1, back))
      (readBound : bound_of bound = ok b)
      (run : user.Conn.open_passive mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c1 port b g = ok (.Err e, c2))
      (error : tcp_error_of e = ok te) :
      Opened s at_ port bound (.Refused te) { s1 with rows := back (some c2) }

theorem host_open_passive_effect (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (port : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound)
    (answer : fictionet_interface_streams.tcp.TcpHostAnswer) (s' : Tcp M Bf Rn Rw Ow) :
    Tcp.host_open_passive mem s at_ port bound = ok (answer, s') ↔
      Opened mem s at_ port bound answer s' := by
  unfold Tcp.host_open_passive
  constructor
  · intro h
    obtain ⟨b, readBound, h⟩ := Library.bind_ok_inv h
    obtain ⟨b1, memory, h⟩ := Library.bind_ok_inv h
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .unfilled memory
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨o, slot, h⟩ := Library.bind_ok_inv h
      obtain ⟨c, rfl⟩ := TcpEffect.Tcp.row_of_has_memory memory slot
      obtain ⟨o1, refusal, h⟩ := Library.bind_ok_inv h
      cases o1 with
      | some e =>
        simp only [] at h
        obtain ⟨te, error, h⟩ := Library.bind_ok_inv h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact .refused memory slot refusal error
      | none =>
        simp only [] at h
        obtain ⟨b2, reuse, h⟩ := Library.bind_ok_inv h
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact .busy memory slot refusal reuse
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨s1, flush, h⟩ := Library.bind_ok_inv h
          obtain ⟨g, next, h⟩ := Library.bind_ok_inv h
          obtain ⟨⟨o2, back⟩, slot1, h⟩ := Library.bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          cases o2 with
          | none =>
            simp only [] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact .gone memory slot refusal reuse flush next slot1
          | some c1 =>
            simp only [] at h
            obtain ⟨⟨r, c2⟩, run, h⟩ := Library.bind_ok_inv h
            simp only [uncurry_apply_pair] at h
            cases r with
            | Ok u =>
              simp only [] at h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact .opened memory slot refusal reuse flush next slot1 readBound run
            | Err e =>
              simp only [] at h
              obtain ⟨te, error, h⟩ := Library.bind_ok_inv h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact .failed memory slot refusal reuse flush next slot1 readBound run error
  · intro run
    obtain ⟨b0, readBound0⟩ := bound_of_ok bound
    cases run with
    | unfilled memory => simp only [readBound0, memory, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | refused memory slot refusal error =>
      simp only [readBound0, memory, slot, bind_ok, ↓reduceIte, refusal, error]
    | busy memory slot refusal reuse =>
      simp only [readBound0, memory, slot, bind_ok, Bool.false_eq_true, ↓reduceIte, refusal, reuse]
    | gone memory slot refusal reuse flush next slot1 =>
      simp only [readBound0, memory, slot, bind_ok, ↓reduceIte, refusal, reuse, flush, next, slot1, uncurry_apply_pair]
    | opened memory slot refusal reuse flush next slot1 readBound run =>
      rw [readBound0] at readBound
      obtain rfl := Result.ok_injective readBound
      simp only [readBound0, memory, slot, bind_ok, ↓reduceIte, refusal, reuse, flush, next, slot1, uncurry_apply_pair,
        run]
    | failed memory slot refusal reuse flush next slot1 readBound run error =>
      rw [readBound0] at readBound
      obtain rfl := Result.ok_injective readBound
      simp only [readBound0, memory, slot, bind_ok, ↓reduceIte, refusal, reuse, flush, next, slot1, uncurry_apply_pair,
        run, error]

end TcpLayerHostOpenPassive
