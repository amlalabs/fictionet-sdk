import Library
import StorageLaws
import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.SocketSync
import FictionetStack.Groups.AUX_GEN_BIT
import FictionetStack.Groups.Stack_impl_sources
import FictionetStack.Groups.sockets_udp_UdpSockets_acquiring_loop
import FictionetStack.Groups.sockets_upper_SocketSet_has_ipv4_bootstrap
import FictionetStack.Groups.sockets_tcp_TcpSockets_mark_input
import StackProofs.Effect.Stack.Addresses
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Stack.Sizes
import StackProofs.Effect.Stack.Sources
import FictionetStack.Groups.facade_aux_gen_set
import FictionetStack.Groups.facade_has_aux_flag
import FictionetStack.Groups.facade_needs_config_sync
import FictionetStack.Groups.iface_InterfaceOf_prepare_sockets_bootstrap
import FictionetStack.Groups.iface_InterfaceOf_sync_sockets_slow
import FictionetStack.Groups.sockets_upper_SocketSet_refresh_ipv4_bootstrap
import FictionetStack.Groups.sockets_upper_SocketSet_unblocked_cold

/-! Generation flags, IPv4 bootstrap scanning, `sync_sockets_slow`, and
`prepare_sockets_bootstrap` over the typed poll relation. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ConfigGen

/-- Exact bit value of `AUX_GEN_BIT` (`1 <<< 63`). -/
theorem aux_gen_bit_ok : AUX_GEN_BIT = ok (9223372036854775808#u64) := by
  unfold AUX_GEN_BIT
  obtain ⟨z, hz, hval, _⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (x := 1#u64) (y := 63#i32) (by decide) (by decide))
  have hEq : z = 9223372036854775808#u64 := UScalar.eq_of_val_eq (by
    simpa [U64.size, U64.numBits, IScalar.toNat] using hval)
  rwa [hEq] at hz

private theorem u64_eq_of_bv_eq {a b : U64} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; simp only [UScalar.mk.injEq]; exact h

private theorem bv_or_and_self (a b : BitVec 64) : (a ||| b) &&& b = b := by
  ext i hi; cases hb : b[i] <;> simp [hb]

private theorem bv_and_not_and_self (a b : BitVec 64) : (a &&& ~~~b) &&& b = 0#64 := by
  ext i hi; cases hb : b[i] <;> simp [hb]

private theorem bv_or_and_not (a b : BitVec 64) : (a ||| b) &&& ~~~b = a &&& ~~~b := by
  ext i hi; cases hb : b[i] <;> simp [hb]

private theorem bv_and_not_idem (a b : BitVec 64) : (a &&& ~~~b) &&& ~~~b = a &&& ~~~b := by
  ext i hi; cases hb : b[i] <;> simp [hb]

private theorem bv_and_not_eq_of_and_zero {a b : BitVec 64} (h : a &&& b = 0#64) :
    a &&& ~~~b = a := by
  ext i hi
  have hi' : (a &&& b)[i] = false := by rw [h]; simp
  simp only [BitVec.getElem_and, BitVec.getElem_not] at hi' ⊢
  cases hb : b[i] <;> simp_all

/-- Masking off `AUX_GEN_BIT` always clears `has_aux_flag`. -/
theorem has_aux_flag_mask_aux (g : U64) :
    facade.has_aux_flag (g &&& ~~~9223372036854775808#u64) = ok false := by
  unfold facade.has_aux_flag
  simp only [aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq]
  have heq : (g &&& ~~~9223372036854775808#u64) &&& 9223372036854775808#u64 = 0#u64 :=
    u64_eq_of_bv_eq (bv_and_not_and_self g.bv (9223372036854775808#u64).bv)
  simpa using heq

/-- Setting the auxiliary flag sets `has_aux_flag` to that boolean. -/
theorem has_aux_flag_aux_gen_set (g : U64) (b : Bool) :
    ∃ g', facade.aux_gen_set g b = ok g' ∧ facade.has_aux_flag g' = ok b := by
  unfold facade.aux_gen_set
  cases b with
  | true =>
    refine ⟨g ||| 9223372036854775808#u64, ?_, ?_⟩
    · simp only [↓reduceIte, aux_gen_bit_ok, Std.bind_ok]
    · unfold facade.has_aux_flag
      simp only [aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq]
      have hbv : ((g ||| 9223372036854775808#u64) &&& 9223372036854775808#u64).bv =
          (9223372036854775808#u64).bv :=
        bv_or_and_self g.bv (9223372036854775808#u64).bv
      have hne : ((g ||| 9223372036854775808#u64) &&& 9223372036854775808#u64) ≠ 0#u64 := by
        intro h
        have := congrArg UScalar.bv h
        rw [hbv] at this
        revert this
        decide
      simpa using hne
  | false =>
    refine ⟨g &&& ~~~9223372036854775808#u64, ?_, has_aux_flag_mask_aux g⟩
    simp only [Bool.false_eq_true, ↓reduceIte, aux_gen_bit_ok, Std.bind_ok, lift]

/-- Clearing the auxiliary bit from `aux_gen_set g b` yields `g &&& ~~~AUX_GEN_BIT`. -/
theorem needs_config_sync_aux_gen_set (g stackGen : U64) (b : Bool) {g' : U64}
    (hset : facade.aux_gen_set g b = ok g') :
    facade.needs_config_sync g' stackGen =
      ok ((g &&& ~~~9223372036854775808#u64) != stackGen) := by
  unfold facade.aux_gen_set at hset
  unfold facade.needs_config_sync
  cases b with
  | true =>
    simp only [↓reduceIte, aux_gen_bit_ok, Std.bind_ok, ok.injEq] at hset
    subst hset
    simp only [aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq]
    have heq : (g ||| 9223372036854775808#u64) &&& ~~~9223372036854775808#u64 =
        g &&& ~~~9223372036854775808#u64 :=
      u64_eq_of_bv_eq (bv_or_and_not g.bv (9223372036854775808#u64).bv)
    rw [heq]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq] at hset
    subst hset
    simp only [aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq]
    have heq : (g &&& ~~~9223372036854775808#u64) &&& ~~~9223372036854775808#u64 =
        g &&& ~~~9223372036854775808#u64 :=
      u64_eq_of_bv_eq (bv_and_not_idem g.bv (9223372036854775808#u64).bv)
    rw [heq]

/-- If `has_aux_flag g = ok false`, masking off `AUX_GEN_BIT` keeps `g`. -/
theorem mask_aux_eq_of_has_aux_false {g : U64}
    (hno : facade.has_aux_flag g = ok false) :
    g &&& ~~~9223372036854775808#u64 = g := by
  unfold facade.has_aux_flag at hno
  simp only [aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq] at hno
  have hzero : g &&& 9223372036854775808#u64 = 0#u64 := by simpa using hno
  exact u64_eq_of_bv_eq (bv_and_not_eq_of_and_zero (congrArg UScalar.bv hzero))

/-- Setting the auxiliary flag on a clean `stackGen` always satisfies
`needs_config_sync = ok false`. -/
theorem needs_config_sync_aux_gen_self {stackGen g' : U64} (b : Bool)
    (hclean : facade.has_aux_flag stackGen = ok false)
    (hset : facade.aux_gen_set stackGen b = ok g') :
    facade.needs_config_sync g' stackGen = ok false := by
  rw [needs_config_sync_aux_gen_set stackGen stackGen b hset,
    mask_aux_eq_of_has_aux_false hclean]
  simp

/-- A socket generation matches a clean stack generation iff no config sync
is needed and the auxiliary bootstrap bit is clear. -/
theorem config_gen_eq_iff {socketsGen stackGen : U64}
    (hclean : facade.has_aux_flag stackGen = ok false) :
    socketsGen = stackGen ↔
      facade.needs_config_sync socketsGen stackGen = ok false ∧
      facade.has_aux_flag socketsGen = ok false := by
  constructor
  · rintro rfl
    refine ⟨?_, hclean⟩
    unfold facade.needs_config_sync
    simp only [aux_gen_bit_ok, Std.bind_ok, lift, mask_aux_eq_of_has_aux_false hclean,
      bne_self_eq_false]
  · rintro ⟨hsync, haux⟩
    unfold facade.needs_config_sync at hsync
    simp only [aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq] at hsync
    have heq : socketsGen &&& ~~~9223372036854775808#u64 = stackGen := by simpa using hsync
    rw [mask_aux_eq_of_has_aux_false haux] at heq
    exact heq

end ConfigGen

section BootstrapAndSync

variable {UM UE Meta Payload UdpRows Addresses : Type}

private theorem acquiring_loop_spec
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (rowsLaw : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (s : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses)
    (rows : Usize) :
    ∀ (fuel : Nat) (atIdx : Usize), rows.val - atIdx.val = fuel →
      ∃ active, sockets.udp.UdpSockets.acquiring_loop udp s rows atIdx = ok active ∧
        (active = true ↔
          ∃ (i : Usize) (sock : fictionet_layer_udp.Socket Meta Payload),
            atIdx.val ≤ i.val ∧ i.val < rows.val ∧
            udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
              s.udp.rows i = ok (some sock) ∧
            sock.bootstrap = fictionet_layer_udp.Bootstrap.Acquiring) := by
  intro fuel
  induction fuel with
  | zero =>
    intro atIdx hfuel
    have hge : ¬ (atIdx < rows) := by scalar_tac
    refine ⟨false, ?_, ?_⟩
    · rw [sockets.udp.UdpSockets.acquiring_loop.eq_def, ite_eq_right hge]
    · constructor
      · intro h; cases h
      · rintro ⟨i, _, hlo, hhi, _⟩; omega
  | succ fuel ih =>
    intro atIdx hfuel
    have hlt : atIdx < rows := by scalar_tac
    obtain ⟨o, _, hrow, _⟩ := rowsLaw.1 s.udp.rows atIdx
    obtain ⟨next, hadd, hnext⟩ := Library.ok_of_spec
      (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize : Usize).val = 1 := rfl
    cases o with
    | none =>
      obtain ⟨active, htail, hiff⟩ := ih next (by omega)
      refine ⟨active, ?_, ?_⟩
      · rw [sockets.udp.UdpSockets.acquiring_loop.eq_def, ite_eq_left hlt]
        simp only [hrow, Std.bind_ok, hadd, htail]
      · rw [hiff]
        constructor
        · rintro ⟨i, sock, hlo, hhi, hread, hboot⟩
          exact ⟨i, sock, by omega, hhi, hread, hboot⟩
        · rintro ⟨i, sock, hlo, hhi, hread, hboot⟩
          by_cases heq : i = atIdx
          · subst heq
            rw [hrow] at hread
            cases Library.ok_inj hread
          · have hne : i.val ≠ atIdx.val := fun h => heq (UScalar.eq_of_val_eq h)
            exact ⟨i, sock, by omega, hhi, hread, hboot⟩
    | some sock =>
      cases hboot : sock.bootstrap with
      | Acquiring =>
        refine ⟨true, ?_, ?_⟩
        · rw [sockets.udp.UdpSockets.acquiring_loop.eq_def, ite_eq_left hlt]
          simp only [hrow, Std.bind_ok, hboot, ↓reduceIte]
        · constructor
          · intro _
            exact ⟨atIdx, sock, Nat.le_refl _, hlt, hrow, hboot⟩
          · intro _; rfl
      | Off =>
        obtain ⟨active, htail, hiff⟩ := ih next (by omega)
        refine ⟨active, ?_, ?_⟩
        · rw [sockets.udp.UdpSockets.acquiring_loop.eq_def, ite_eq_left hlt]
          simp only [hrow, Std.bind_ok, hboot, Bool.false_eq_true, ↓reduceIte, hadd, htail]
        · rw [hiff]
          constructor
          · rintro ⟨i, sock', hlo, hhi, hread, hb⟩
            exact ⟨i, sock', by omega, hhi, hread, hb⟩
          · rintro ⟨i, sock', hlo, hhi, hread, hb⟩
            by_cases heq : i = atIdx
            · subst heq
              rw [hrow] at hread
              obtain rfl := Option.some.inj (Library.ok_inj hread)
              rw [hboot] at hb
              cases hb
            · have hne : i.val ≠ atIdx.val := fun h => heq (UScalar.eq_of_val_eq h)
              exact ⟨i, sock', by omega, hhi, hread, hb⟩

/-- `UdpSockets.acquiring` scans all UDP rows and returns `true` iff some live
row has `bootstrap = .Acquiring`. -/
theorem udp_acquiring_iff
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (rowsLaw : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (s : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses)
    {n : Usize}
    (countRead : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      s.udp.rows = ok n) :
    ∃ active, sockets.udp.UdpSockets.acquiring udp s = ok active ∧
      (active = true ↔
        ∃ (i : Usize) (sock : fictionet_layer_udp.Socket Meta Payload), i.val < n.val ∧
          udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
            s.udp.rows i = ok (some sock) ∧
          sock.bootstrap = fictionet_layer_udp.Bootstrap.Acquiring) := by
  obtain ⟨active, hloop, hiff⟩ := acquiring_loop_spec udp rowsLaw s n n.val 0#usize (by simp)
  refine ⟨active, ?_, ?_⟩
  · unfold sockets.udp.UdpSockets.acquiring sockets.udp.UdpSockets.rows
    rw [countRead, Std.bind_ok, hloop]
  · rw [hiff]
    constructor
    · rintro ⟨i, sock, _, hhi, hread, hb⟩; exact ⟨i, sock, hhi, hread, hb⟩
    · rintro ⟨i, sock, hhi, hread, hb⟩; exact ⟨i, sock, Nat.zero_le _, hhi, hread, hb⟩

end BootstrapAndSync

#print axioms aux_gen_bit_ok
#print axioms has_aux_flag_mask_aux
#print axioms has_aux_flag_aux_gen_set
#print axioms needs_config_sync_aux_gen_set
#print axioms needs_config_sync_aux_gen_self
#print axioms config_gen_eq_iff
#print axioms udp_acquiring_iff
end StackGlue.Poll
