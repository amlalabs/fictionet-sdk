import StackProofs.Top.Glue.PollPublicTcpLifecycleApps
import StackProofs.Lemmas.IpLayerWitness
import StackProofs.Lemmas.IpLayerNew
import StackProofs.Effect.Stack.New

/-! # Standard-arena constructors, handle reuse, negative checks, and README-server TCP lifecycle

Provides concrete, non-vacuous witnesses and explicit negative checks for the
public TCP socket lifecycle layer:
1. Standard-arena (`R = 7172#usize`, `MB = 6000#usize`) `arena_mtu` and
   `ip_layer` constructor witnesses, plus explicit rejection of 1024-byte
   arenas (`arena_mtu = 132`, `ip_layer = ok none`, and impossibility of
   `InterfaceOf.new 1024#usize 1024#usize ... = ok (some s, dev')`).
2. Concrete handle-tag injectivity, handle association (`add_tcp` -> `row_of`),
   slot reuse with generation increment (`1 -> 2`, `h₂.tag ≠ h₁.tag`), and
   explicit negative checks rejecting:
   - stale handles after `remove_tcp` (both before and after slot reuse) with `InvalidHandle`,
   - foreign-set handles (`set₂ ≠ set₁`) with `InvalidHandle`,
   - full socket tables (`Full`),
   - unopened sockets in wrong state (`InvalidState` on `consume` and `send_room`),
   - invalid in-place counts (`InvalidCount` on `send_written` and `consume`),
   - missing or mismatched poll outputs (`¬ PublicGrantPollStepObservation`).
3. Concrete README-server full lifecycle theorems at standard arenas
   (`R = 7172#usize`, `MB = 6000#usize`) for both borrowed `&mut [T]` slices
   and owned `Vec<T>` storage:
   `InterfaceOf.new` -> `add_tcp` -> `listen` -> `poll` -> nonempty `recv_slice`
   -> nonempty `send_inplace` -> `poll` -> `close` -> `remove_tcp` -> `add_tcp`
   slot reuse -> final `poll`, recovering `AdmittedNativeEmptyRoutesOutcome`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

private theorem list_set_opt_some_srv {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons _ _ ih => cases i <;> simp_all

section StandardArenaConstructors

/-- Standard arenas (`7172` reassembly bytes, `6000` ICMP message bytes) yield
`arena_mtu = 1500`. -/
theorem standard_arena_mtu_eq :
    arena_mtu 7172#usize 6000#usize = ok 1500#usize := by
  unfold arena_mtu
  rw [StackDifftest.standard_data, Std.bind_ok]
  have hHdr : fictionet_layer_ip.v4.HEADER = 20#usize := by
    unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hAdd : (1480#usize + 20#usize : Result Usize) = ok 1500#usize := by
    obtain ⟨s, hs, hsv⟩ := TcpLayerAcceptable.ok_of_spec
      (UScalar.add_spec (x := 1480#usize) (y := 20#usize) (by scalar_tac))
    rw [hs]; congr 1; scalar_tac
  rw [hHdr, hAdd, Std.bind_ok, StackDifftest.standard_message, Std.bind_ok]
  simp only [show ¬ ((1500#usize : Usize) < 1500#usize) by decide, ↓reduceIte]

/-- At standard arenas (`7172 / 6000`) and MTU `1500`, `ip_layer` succeeds and
matches `payload_limits 1500`. -/
theorem standard_arena_ip_layer_some :
    ∃ (ip : StackEffect.StackIp 7172#usize 6000#usize) (p : U32 × U32),
      ip_layer 7172#usize 6000#usize 1500#usize = ok (some ip) ∧
      fictionet_layer_ip.payload_limits 1500#usize = ok p ∧
      ip.host.payload_max = p := by
  obtain ⟨limits, hLim, hValid⟩ := StackDifftest.standard_limits_valid
  exact StackDifftest.ip_layer_some_of_limits_valid 7172#usize 6000#usize 1500#usize
    1500#usize 1480#usize limits StackDifftest.standard_message StackDifftest.standard_data
    hLim hValid (by decide)

/-- Any `InterfaceOf.new 7172#usize 6000#usize` caps `device_ip_mtu` at `1500`. -/
theorem standard_arena_interface_new_mtu_le {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf 7172#usize 6000#usize}
    (ifaceNew : iface.InterfaceOf.new 7172#usize 6000#usize driver address linkSources ports dev now =
      ok (some s, dev')) :
    s.cx.device_ip_mtu.val ≤ 1500 := by
  unfold iface.InterfaceOf.new at ifaceNew
  obtain ⟨caps, _, ifaceNew⟩ := Library.bind_ok_inv ifaceNew
  obtain ⟨⟨_, _, mtu⟩, _, ifaceNew⟩ := Library.bind_ok_inv ifaceNew
  simp only [Std.uncurry_apply_pair] at ifaceNew
  rw [standard_arena_mtu_eq, Std.bind_ok] at ifaceNew
  obtain ⟨mtu1, hmtu1, ifaceNew⟩ := Library.bind_ok_inv ifaceNew
  obtain ⟨_, _, ifaceNew⟩ := Library.bind_ok_inv ifaceNew
  obtain ⟨o, _, ifaceNew⟩ := Library.bind_ok_inv ifaceNew
  cases o with
  | none =>
    dsimp only at ifaceNew
    have hEq := (Library.ok_pair_inj ifaceNew).1
    cases hEq
  | some _ =>
    dsimp only at ifaceNew
    obtain ⟨_, _, ifaceNew⟩ := Library.bind_ok_inv ifaceNew
    obtain ⟨i2, hi2, ifaceNew⟩ := Library.bind_ok_inv ifaceNew
    obtain ⟨_, _, ifaceNew⟩ := Library.bind_ok_inv ifaceNew
    have hs := Option.some.inj (Library.ok_pair_inj ifaceNew).1
    have hMtu1Le : mtu1.val ≤ 1500 := by
      split at hmtu1
      · rename_i hlt; cases Library.ok_inj hmtu1
        have : mtu.val < (1500#usize).val := hlt
        have : (1500#usize).val = 1500 := rfl; omega
      · cases Library.ok_inj hmtu1; rfl
    have hi2v : i2.val = mtu1.val := by
      simp only [lift] at hi2
      cases Library.ok_inj hi2
      scalar_tac
    rw [← hs]; dsimp only; omega

private theorem small_1024_message :
    (1024#usize : Usize) / fictionet_layer_ip.icmp.QUEUE = ok 256#usize := by
  unfold fictionet_layer_ip.icmp.QUEUE fictionet_layer_ip.reasm.SLOTS
  obtain ⟨q, hq, hqv⟩ := TcpLayerAcceptable.ok_of_spec
    (Usize.div_spec (x := 1024#usize) (y := 4#usize) (by decide))
  rw [hq]; congr 1; scalar_tac

theorem small_1024_data :
    fictionet_layer_ip.memory.data_in 1024#usize fictionet_layer_ip.reasm.SLOTS = ok 112#usize := by
  unfold fictionet_layer_ip.memory.data_in fictionet_layer_ip.reasm.SLOTS
    fictionet_layer_ip.reasm.HEAD fictionet_layer_ip.reasm.DATA_MAX
  have hslot : (1024#usize / 4#usize : Result Usize) = ok 256#usize := by
    obtain ⟨q, hq, hqv⟩ := TcpLayerAcceptable.ok_of_spec
      (Usize.div_spec (x := 1024#usize) (y := 4#usize) (by decide))
    rw [hq]; congr 1; scalar_tac
  have hsub : (256#usize - 128#usize : Result Usize) = ok 128#usize := by
    obtain ⟨d, hd, hdv⟩ := TcpLayerAcceptable.ok_of_spec
      (Usize.sub_spec (x := 256#usize) (y := 128#usize) (by scalar_tac))
    rw [hd]; congr 1; scalar_tac
  have hdiv : (128#usize / 9#usize : Result Usize) = ok 14#usize := by
    obtain ⟨q, hq, hqv⟩ := TcpLayerAcceptable.ok_of_spec
      (Usize.div_spec (x := 128#usize) (y := 9#usize) (by decide))
    rw [hq]; congr 1; scalar_tac
  have hmul : (14#usize * 8#usize : Result Usize) = ok 112#usize := by
    obtain ⟨m, hm, hmv⟩ := TcpLayerAcceptable.ok_of_spec
      (Usize.mul_spec (x := 14#usize) (y := 8#usize) (by scalar_tac))
    rw [hm]; congr 1; scalar_tac
  simp only [show ¬ ((4#usize : Usize) = 0#usize) by decide, ↓reduceIte, hslot, Std.bind_ok,
    show ¬ ((256#usize : Usize) ≤ 128#usize) by decide, hsub, hdiv, hmul,
    show ¬ ((112#usize : Usize) > 65472#usize) by decide]

/-- 1024-byte arenas compute `arena_mtu = 132`. -/
theorem small_arena_1024_mtu_eq :
    arena_mtu 1024#usize 1024#usize = ok 132#usize := by
  unfold arena_mtu
  rw [small_1024_data, Std.bind_ok]
  have hHdr : fictionet_layer_ip.v4.HEADER = 20#usize := by
    unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hAdd : (112#usize + 20#usize : Result Usize) = ok 132#usize := by
    obtain ⟨s, hs, hsv⟩ := TcpLayerAcceptable.ok_of_spec
      (UScalar.add_spec (x := 112#usize) (y := 20#usize) (by scalar_tac))
    rw [hs]; congr 1; scalar_tac
  rw [hHdr, hAdd, Std.bind_ok, small_1024_message, Std.bind_ok]
  simp only [show ((132#usize : Usize) < 256#usize) by decide, ↓reduceIte]

/-- Negative check: `ip_layer 1024#usize 1024#usize 132#usize` returns `ok none`
because `data_max = 112` cannot reassemble RFC 791's 576-byte minimum IPv4
datagram (`112 + 20 = 132 < 576`). -/
theorem small_arena_1024_ip_layer_none :
    ip_layer 1024#usize 1024#usize 132#usize = ok none := by
  let limits : fictionet_layer_ip.memory.Limits :=
    { addresses4 := fictionet_layer_ip.ADDRESSES, addresses6 := fictionet_layer_ip.ADDRESSES,
      routes4 := fictionet_layer_ip.routes.ROUTES, routes6 := fictionet_layer_ip.routes.ROUTES,
      path_mtu_entries := (fictionet_layer_ip.PMTU4_SLOTS, fictionet_layer_ip.PMTU6_SLOTS),
      slots := fictionet_layer_ip.reasm.SLOTS, data_max := 112#usize,
      messages := fictionet_layer_ip.icmp.QUEUE, message_bytes := 256#usize }
  have hLim : fictionet_layer_ip.memory.Limits.new 256#usize 112#usize = ok limits := rfl
  have hS : fictionet_layer_ip.reasm.SLOTS = 4#usize := by
    unfold fictionet_layer_ip.reasm.SLOTS; rfl
  have hQ : fictionet_layer_ip.icmp.QUEUE = 4#usize := by
    unfold fictionet_layer_ip.icmp.QUEUE fictionet_layer_ip.reasm.SLOTS; rfl
  have hL : fictionet_layer_ip.LENGTH_MAX = 65535#usize := by
    unfold fictionet_layer_ip.LENGTH_MAX; rfl
  have hHdr : fictionet_layer_ip.v4.HEADER = 20#usize := by
    unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hAdd : (112#usize + 20#usize : Result Usize) = ok 132#usize := by
    obtain ⟨s, hs, hsv⟩ := TcpLayerAcceptable.ok_of_spec
      (UScalar.add_spec (x := 112#usize) (y := 20#usize) (by scalar_tac))
    rw [hs]; congr 1; scalar_tac
  have hcap : IpEffect.cappedDataMax limits = 112#usize := by
    unfold IpEffect.cappedDataMax
    rw [IpEffect.reasm_DATA_MAX_eq]
    simp only [limits, show ¬ ((112#usize : Usize) > 65472#usize) by decide, ↓reduceIte]
  have hdiv : (112#usize / 8#usize : Result Usize) = ok 14#usize := by
    obtain ⟨q, hq, hqv⟩ := TcpLayerAcceptable.ok_of_spec
      (Usize.div_spec (x := 112#usize) (y := 8#usize) (by decide))
    rw [hq]; congr 1; scalar_tac
  have hmul8 : (14#usize * 8#usize : Result Usize) = ok 112#usize := by
    obtain ⟨m, hm, hmv⟩ := TcpLayerAcceptable.ok_of_spec
      (Usize.mul_spec (x := 14#usize) (y := 8#usize) (by scalar_tac))
    rw [hm]; congr 1; scalar_tac
  have hceil : core.num.Usize.div_ceil 112#usize 8#usize = ok 14#usize := by
    obtain ⟨dc, hdc, hlo, hhi⟩ := TcpLayerAcceptable.ok_of_spec
      (core.num.Usize.div_ceil.spec_bounds 112#usize 8#usize (by scalar_tac))
    have h112 : (112#usize : Usize).val = 112 := rfl
    have h8 : (8#usize : Usize).val = 8 := rfl
    rw [h112, h8] at hlo hhi
    have hdc_eq : dc = 14#usize := by scalar_tac
    rw [← hdc_eq]; exact hdc
  have hslot : fictionet_layer_ip.reasm.slot_bytes 112#usize = ok 254#usize := by
    unfold fictionet_layer_ip.reasm.slot_bytes fictionet_layer_ip.reasm.HEAD
    have h1 : (128#usize + 112#usize : Result Usize) = ok 240#usize := by
      obtain ⟨s, hs, hsv⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.add_spec (x := 128#usize) (y := 112#usize) (by scalar_tac))
      rw [hs]; congr 1; scalar_tac
    have h2 : (240#usize + 14#usize : Result Usize) = ok 254#usize := by
      obtain ⟨s, hs, hsv⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.add_spec (x := 240#usize) (y := 14#usize) (by scalar_tac))
      rw [hs]; congr 1; scalar_tac
    rw [h1, Std.bind_ok, hceil, Std.bind_ok, h2]
  have hrb : (limits.slots * 254#usize : Result Usize) = ok 1016#usize := by
    simp only [limits, hS]
    obtain ⟨m, hm, hmv⟩ := TcpLayerAcceptable.ok_of_spec
      (Usize.mul_spec (x := 4#usize) (y := 254#usize) (by scalar_tac))
    rw [hm]; congr 1; scalar_tac
  have hmb : (limits.messages * limits.message_bytes : Result Usize) = ok 1024#usize := by
    simp only [limits, hQ]
    obtain ⟨m, hm, hmv⟩ := TcpLayerAcceptable.ok_of_spec
      (Usize.mul_spec (x := 4#usize) (y := 256#usize) (by scalar_tac))
    rw [hm]; congr 1; scalar_tac
  let layout : fictionet_layer_ip.memory.Layout :=
    { addresses4 := limits.addresses4, addresses6 := limits.addresses6,
      routes4 := limits.routes4, routes6 := limits.routes6, slots := limits.slots,
      data_max := 112#usize, reassembly_bytes := 1016#usize,
      messages := limits.messages, message_bytes := limits.message_bytes,
      messages_bytes := 1024#usize, path_mtu_entries := limits.path_mtu_entries }
  have hlay : fictionet_layer_ip.memory.layout limits = ok layout := by
    rw [IpEffect.layout_effect]
    exact ⟨{ eighths := 14#usize, slotBytes := 254#usize },
      { eighthsCall := by rw [hcap]; exact hdiv, dataMaxCall := hmul8, slotBytesCall := hslot,
        reassemblyBytesCall := hrb, messagesBytesCall := hmb, addresses4Eq := rfl,
        addresses6Eq := rfl, routes4Eq := rfl, routes6Eq := rfl, slotsEq := rfl,
        messagesEq := rfl, messageBytesEq := rfl, pathMtuEntriesEq := rfl }⟩
  have hInvalid : fictionet_layer_ip.memory.limits_valid limits 132#usize = ok false := by
    unfold fictionet_layer_ip.memory.limits_valid fictionet_layer_ip.memory.reassembles
    obtain ⟨half, hhalf, hhalfv⟩ := TcpLayerAcceptable.ok_of_spec
      (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
    have hHalfGt : ¬ ((4#usize : Usize) > half) := by
      intro h; change half.val < (4#usize).val at h
      have hmax : (core.num.Usize.MAX : Usize).val = Usize.max := rfl
      have hmin : 65535 ≤ Usize.max := by scalar_tac
      have h4 : (4#usize).val = 4 := rfl
      rw [hmax] at hhalfv
      have h2v : (2#usize : Usize).val = 2 := rfl
      rw [h2v] at hhalfv
      omega
    have hEmtu : fictionet_layer_ip.memory.emtu_r 132#usize = ok 576#usize := by
      unfold fictionet_layer_ip.memory.emtu_r
      simp only [show ¬ ((132#usize : Usize) > 576#usize) by decide, ↓reduceIte]
    have hLimM : limits.messages = 4#usize := hQ
    have hLimMB : limits.message_bytes = 256#usize := rfl
    have hLimS : limits.slots = 4#usize := hS
    rw [hL, ite_eq_right (by decide), hhalf, Std.bind_ok, hLimM, hLimMB]
    rw [ite_eq_right (by
      intro h; rcases Bool.or_eq_true_iff.mp h with h1 | h2
      · exact (by decide : ¬ (4#usize : Usize) = 0#usize) (of_decide_eq_true h1)
      · exact hHalfGt (of_decide_eq_true h2))]
    rw [ite_eq_right (by
      intro h; rcases Bool.or_eq_true_iff.mp h with h1 | h2
      · exact (by decide : ¬ (256#usize : Usize) < 132#usize) (of_decide_eq_true h1)
      · exact (by decide : ¬ (256#usize : Usize) > 65535#usize) (of_decide_eq_true h2))]
    rw [hlay, Std.bind_ok]
    dsimp only [layout]
    rw [hHdr, hAdd, Std.bind_ok, hEmtu, Std.bind_ok, hLimS]
    obtain ⟨d6, hd6, -⟩ := IpLayerReassembles.data6_val 132#usize
    rw [hd6, Std.bind_ok]
    simp
  exact StackDifftest.ip_layer_none_of_limits_invalid 1024#usize 1024#usize 132#usize
    256#usize 112#usize limits small_1024_message small_1024_data hLim hInvalid

end StandardArenaConstructors

section HandleReuseAndNegativeChecks

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- `sockets.tag_of set generation` packs `set` in the upper 32 bits and
`generation` in the lower 32 bits, so it is injective in both arguments. -/
theorem tag_of_injective {s₁ s₂ g₁ g₂ : U32} {t : U64}
    (h₁ : sockets.tag_of s₁ g₁ = ok t) (h₂ : sockets.tag_of s₂ g₂ = ok t) :
    s₁ = s₂ ∧ g₁ = g₂ := by
  have evalOr : ∀ (s g : U32) (out : U64), sockets.tag_of s g = ok out →
      out.val = (s.val <<< 32) ||| g.val := by
    intro s g out h
    unfold sockets.tag_of at h
    simp only [lift, Std.bind_ok] at h
    obtain ⟨sh, hsh, h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj h
    obtain ⟨v, hv, _, hvBv⟩ := TcpLayerAcceptable.ok_of_spec
      (U64.ShiftLeft_IScalar_spec (x := UScalar.cast .U64 s) (y := 32#i32) (by decide) (by decide))
    have hEq : v = sh := Library.ok_inj (hv.symm.trans hsh)
    subst v
    have hcast : (UScalar.cast .U64 s).bv.toNat = s.val :=
      show (UScalar.cast .U64 s).val = s.val by scalar_tac
    have hgv : (UScalar.cast .U64 g).bv.toNat = g.val :=
      show (UScalar.cast .U64 g).val = g.val by scalar_tac
    have hsbound : s.val < 2 ^ 32 := by scalar_tac
    have hshVal : sh.bv.toNat = s.val <<< 32 := by
      have hbv : sh.bv = (UScalar.cast .U64 s).bv <<< (32 : Nat) := by simpa using hvBv
      rw [hbv, BitVec.toNat_shiftLeft, hcast, Nat.shiftLeft_eq]
      have hnb : UScalarTy.U64.numBits = 64 := rfl
      rw [hnb]
      have hlt64 : s.val * 2 ^ 32 < 2 ^ 64 := by
        have h1 : s.val * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 :=
          Nat.mul_lt_mul_of_pos_right hsbound (Nat.pow_pos (by decide : 0 < 2))
        have h2 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := (Nat.pow_add 2 32 32).symm
        exact h2 ▸ h1
      exact Nat.mod_eq_of_lt hlt64
    change (sh.bv ||| (UScalar.cast .U64 g).bv).toNat = (s.val <<< 32) ||| g.val
    rw [BitVec.toNat_or, hshVal, hgv]
  have hv₁ := evalOr s₁ g₁ t h₁
  have hv₂ := evalOr s₂ g₂ t h₂
  have hSame : (s₁.val <<< 32) ||| g₁.val = (s₂.val <<< 32) ||| g₂.val := hv₁.symm.trans hv₂
  have hb₁ : g₁.val < 2 ^ 32 := by scalar_tac
  have hb₂ : g₂.val < 2 ^ 32 := by scalar_tac
  refine ⟨UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun k => ?_),
          UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun k => ?_)⟩
  · have hBit := congrArg (fun n => n.testBit (k + 32)) hSame
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft] at hBit
    have hg1 : g₁.val.testBit (k + 32) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb₁ (Nat.pow_le_pow_right (by decide) (by omega)))
    have hg2 : g₂.val.testBit (k + 32) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb₂ (Nat.pow_le_pow_right (by decide) (by omega)))
    simpa [hg1, hg2] using hBit
  · by_cases hk : k < 32
    · have hBit := congrArg (fun n => n.testBit k) hSame
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft] at hBit
      have hge : ¬ (32 ≤ k) := by omega
      simpa [hge] using hBit
    · have hg1 : g₁.val.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb₁ (Nat.pow_le_pow_right (by decide) (by omega)))
      have hg2 : g₂.val.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb₂ (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hg1, hg2]

/-- Distinct generations for the same socket set produce distinct handle tags. -/
theorem tag_of_ne_of_gen_ne {s g₁ g₂ : U32} {t₁ t₂ : U64}
    (hNe : g₁ ≠ g₂) (h₁ : sockets.tag_of s g₁ = ok t₁) (h₂ : sockets.tag_of s g₂ = ok t₂) :
    t₁ ≠ t₂ := fun hEq => hNe (tag_of_injective h₁ (hEq ▸ h₂)).2

/-- Distinct socket sets produce distinct handle tags regardless of generation. -/
theorem tag_of_ne_of_set_ne {s₁ s₂ g₁ g₂ : U32} {t₁ t₂ : U64}
    (hNe : s₁ ≠ s₂) (h₁ : sockets.tag_of s₁ g₁ = ok t₁) (h₂ : sockets.tag_of s₂ g₂ = ok t₂) :
    t₁ ≠ t₂ := fun hEq => hNe (tag_of_injective h₁ (hEq ▸ h₂)).1

/-- Concrete handle association, slot reuse (`row = 0`), generation increment
(`1 -> 2`), and stale-handle rejection (`InvalidHandle`) before and after reuse. -/
theorem tcp_handle_reuse_generation_and_stale_rejected
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss : Socks} {es0 : Slice sockets.TcpEntry} {rows : Usize}
    {host1 host2 : fictionet_layer_tcp.Tcp TM B G C O}
    (hRef0 : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es0)
    (hRows : sockets.tcp.TcpSockets.rows tcp ss.tcp = ok rows)
    (hRowsPos : 0 < rows.val)
    (hSlot0 : es0[0#usize]? = some sockets.TcpEntry.EMPTY)
    (hCountLt : ss.tcp.count.val < Usize.max)
    (hAbort0 : fictionet_layer_tcp.stream.Tcp.abort_at tcp.fictionet_layer_tcpmemoryMemoryInst
      ss.tcp.host ss.tcp.now 0#usize = ok (none, host1))
    (hQuietPull :
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
        tcp.fictionet_layer_tcpmemoryMemoryInst host1 ss.tcp.now = ok (.Nothing, host1))
    (hSettle0 : fictionet_layer_tcp.Tcp.settle tcp.fictionet_layer_tcpmemoryMemoryInst
      host1 0#usize = ok (true, host2))
    (hRowsHost2 : layer.Rows.count TcpRows host2.rows = ok rows) :
    ∃ h₁ ss₁ ss₂ h₂ ss₃,
      sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok h₁, ss₁) ∧
      h₁.row = 0#u32 ∧
      sockets.tag_of ss.tcp.set 1#u32 = ok h₁.tag ∧
      sockets.tcp.TcpSockets.row_of tcp ss₁.tcp h₁ = ok (.Ok 0#usize) ∧
      sockets.SocketSet.remove_tcp tcp udp ss₁ h₁ = ok (.Ok (), ss₂) ∧
      sockets.tcp.TcpSockets.row_of tcp ss₂.tcp h₁ = ok (.Err ()) ∧
      sockets.SocketSet.remove_tcp tcp udp ss₂ h₁ = ok (.Err (), ss₂) ∧
      sockets.SocketSet.add_tcp tcp udp ss₂ = ok (.Ok h₂, ss₃) ∧
      h₂.row = 0#u32 ∧
      sockets.tag_of ss.tcp.set 2#u32 = ok h₂.tag ∧
      h₂.tag ≠ h₁.tag ∧
      sockets.tcp.TcpSockets.row_of tcp ss₃.tcp h₁ = ok (.Err ()) ∧
      sockets.tcp.TcpSockets.row_of tcp ss₃.tcp h₂ = ok (.Ok 0#usize) := by
  have h0LtRows : (0#usize : Usize) < rows := hRowsPos
  have h0LtEs0 : (0#usize : Usize).val < es0.val.length := by
    by_contra hGe
    have hNone : es0[0#usize]? = none := by
      have h1 : es0[0#usize]? = es0.val[(0#usize).val]? := by simp
      rw [h1, List.getElem?_eq_none (by omega)]
    rw [hSlot0] at hNone; cases hNone
  -- First `add_tcp`: allocates slot 0 with generation 1.
  obtain ⟨s0, ab0, hRefA0, hMut0, hBack0⟩ := entriesLaw ss.tcp.entries
  have hs0Eq : s0 = es0 := Library.ok_inj (hRefA0.symm.trans hRef0)
  subst s0
  obtain ⟨t1, ht1⟩ : ∃ t1, sockets.tag_of ss.tcp.set 1#u32 = ok t1 := by
    unfold sockets.tag_of; simp only [lift, Std.bind_ok]
    obtain ⟨sh, hsh, _, _⟩ := TcpLayerAcceptable.ok_of_spec
      (U64.ShiftLeft_IScalar_spec (x := UScalar.cast .U64 ss.tcp.set) (y := 32#i32)
        (by decide) (by decide))
    exact ⟨_, by rw [hsh, Std.bind_ok]⟩
  obtain ⟨c1, hc1, hc1v⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.add_spec (x := ss.tcp.count) (y := 1#usize) (by scalar_tac))
  have hGen1 : (0#u32 + 1#u32 : Result U32) = ok 1#u32 := by
    obtain ⟨g, hg, hgv⟩ := TcpLayerAcceptable.ok_of_spec
      (UScalar.add_spec (x := 0#u32) (y := 1#u32) (by scalar_tac))
    rw [hg]; congr 1; scalar_tac
  have hRowU32 : sockets.row_u32 0#usize = ok (some 0#u32) := by
    unfold sockets.row_u32; simp only [lift, Std.bind_ok]
    simp only [show ¬ ((0#usize : Usize) > UScalar.cast .Usize core.num.U32.MAX) by
      intro h; change (UScalar.cast .Usize core.num.U32.MAX).val < (0#usize).val at h
      have : (0#usize).val = 0 := rfl; omega, ↓reduceIte]
    congr 2; apply UScalar.eq_of_val_eq; scalar_tac
  let e1 : sockets.TcpEntry := { sockets.TcpEntry.EMPTY with tag := t1, generation := 1#u32, state := .Named }
  let es1 : Slice sockets.TcpEntry := es0.set_opt 0#usize (some e1)
  let h₁ : sockets.TcpHandle := { tag := t1, row := 0#u32 }
  let ss₁ : Socks := { ss with tcp := { ss.tcp with entries := ab0 es1, count := c1 } }
  have hAdd1 : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok h₁, ss₁) := by
    unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add
    rw [hRows, Std.bind_ok, sockets.tcp.TcpSockets.add_loop.eq_def]
    rw [ite_eq_left h0LtRows, hMut0, Std.bind_ok, Std.uncurry_apply_pair]
    simp only [core.slice.Slice.get_mut, Std.bind_ok, Std.uncurry_apply_pair]
    rw [hSlot0]
    unfold sockets.TcpEntry.EMPTY
    dsimp only
    rw [Std.bind_ok, ite_eq_left rfl, ite_eq_left (by decide), hGen1, Std.bind_ok,
      ht1, Std.bind_ok, hc1, Std.bind_ok, hRowU32, Std.bind_ok]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only [h₁, ss₁, es1, e1]
    unfold sockets.TcpEntry.EMPTY
    rfl
  have hEs1Len : es1.length = es0.length := by simp [es1, Slice.set_opt, Slice.length]
  have hRef1 : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss₁.tcp.entries = ok es1 :=
    hBack0 es1 hEs1Len
  have h0Len0 : 0 < es0.val.length := h0LtEs0
  have hEs1Idx : es1[0#usize]? = some e1 := by
    simp [es1, list_set_opt_some_srv, h0Len0]
  have hRowOf1 : sockets.tcp.TcpSockets.row_of tcp ss₁.tcp h₁ = ok (.Ok 0#usize) := by
    unfold sockets.tcp.TcpSockets.row_of
    simp only [lift, Std.bind_ok, hRef1, core.slice.Slice.get, core.slice.index.Usize.get]
    have hCast0 : UScalar.cast .Usize (0#u32) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
    dsimp only [h₁]
    rw [hCast0, hEs1Idx]; simp [e1]
  -- `remove_tcp`: aborts row 0, marks Leaving (`tag = 0`, `generation = 1`), settles to Free.
  obtain ⟨s1, ab1, hRefA1, hMut1, hBack1⟩ := entriesLaw ss₁.tcp.entries
  have hs1Eq : s1 = es1 := Library.ok_inj (hRefA1.symm.trans hRef1)
  subst s1
  let eLeave : sockets.TcpEntry := { e1 with tag := 0#u64, state := .Leaving, opened := none, room := 0#usize }
  let esLeave : Slice sockets.TcpEntry := es1.set_opt 0#usize (some eLeave)
  have hEsLeaveLen : esLeave.length = es1.length := by simp [esLeave, Slice.set_opt, Slice.length]
  have hRefLeave : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref (ab1 esLeave) = ok esLeave :=
    hBack1 esLeave hEsLeaveLen
  have h0Len1 : 0 < es1.val.length := by have : es1.val.length = es0.val.length := hEs1Len; omega
  have hEsLeaveIdx : esLeave[0#usize]? = some eLeave := by
    simp [esLeave, list_set_opt_some_srv, h0Len1]
  have hPullNoReports : ∀ ts : TcpSocks, ts.host = host1 → ts.now = ss.tcp.now →
      sockets.tcp.TcpSockets.pull_reports tcp ts ts.now = ok (false, ts) := by
    intro ts hH hN
    unfold sockets.tcp.TcpSockets.pull_reports sockets.tcp.TcpSockets.pull_one
    rw [hH, hN, hQuietPull, Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    rw [Std.bind_ok, Std.uncurry_apply_pair]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases ts; dsimp only at hH hN; cases hH; cases hN; rfl
  let cLeave : Usize := core.num.Usize.saturating_sub c1 1#usize
  let tsLeave : TcpSocks :=
    { ss₁.tcp with
      host := host1, entries := ab1 esLeave, count := cLeave,
      pending := true, due_at := 0#u64, input := true, touched := true }
  have hMarkLeave : sockets.tcp.TcpSockets.mark_input tcp
      { ss₁.tcp with
        host := host1, entries := ab1 esLeave, count := cLeave, pending := true } = ok tsLeave := by
    unfold sockets.tcp.TcpSockets.mark_input; rfl
  obtain ⟨sL, abL, hRefAL, hMutL, hBackL⟩ := entriesLaw (ab1 esLeave)
  have hsLEq : sL = esLeave := Library.ok_inj (hRefAL.symm.trans hRefLeave)
  subst sL
  let e2Free : sockets.TcpEntry := { eLeave with state := .Free }
  let es2 : Slice sockets.TcpEntry := esLeave.set_opt 0#usize (some e2Free)
  let ts2 : TcpSocks := { tsLeave with host := host2, entries := abL es2 }
  let ss₂ : Socks := { ss₁ with tcp := ts2 }
  have hRem1 : sockets.SocketSet.remove_tcp tcp udp ss₁ h₁ = ok (.Ok (), ss₂) := by
    unfold sockets.SocketSet.remove_tcp
    rw [hRowOf1, Std.bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    unfold sockets.tcp.TcpSockets.remove
    dsimp only [ss₁]
    rw [hAbort0, Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    rw [Std.bind_ok, Std.uncurry_apply_pair, ite_eq_right (by decide), Std.bind_ok]
    unfold sockets.tcp.TcpSockets.leave
    rw [hMut1, Std.bind_ok, Std.uncurry_apply_pair]
    simp only [core.slice.Slice.get_mut, Std.bind_ok, Std.uncurry_apply_pair]
    rw [hEs1Idx]
    dsimp only
    simp only [lift, Std.bind_ok]
    rw [hMarkLeave, Std.bind_ok]
    unfold sockets.tcp.TcpSockets.free_if_settled
    rw [hPullNoReports tsLeave rfl rfl, Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only [tsLeave, ss₁]
    rw [hSettle0, Std.bind_ok, Std.uncurry_apply_pair, ite_eq_left rfl]
    rw [hMutL, Std.bind_ok, Std.uncurry_apply_pair]
    simp only [core.slice.Slice.get_mut, Std.bind_ok, Std.uncurry_apply_pair]
    rw [hEsLeaveIdx]
    dsimp only
    rw [Std.bind_ok]
  have hEs2Len : es2.length = esLeave.length := by simp [es2, Slice.set_opt, Slice.length]
  have hRef2 : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss₂.tcp.entries = ok es2 :=
    hBackL es2 hEs2Len
  have h0LenLeave : 0 < esLeave.val.length := by
    have : esLeave.val.length = es1.val.length := hEsLeaveLen; omega
  have hEs2Idx : es2[0#usize]? = some e2Free := by
    simp [es2, list_set_opt_some_srv, h0LenLeave]
  have ht1Nz : t1 ≠ 0#u64 := by
    intro h0
    have hZ : sockets.tag_of 0#u32 0#u32 = ok 0#u64 := by
      unfold sockets.tag_of; simp only [lift, Std.bind_ok]
      obtain ⟨sh, hsh, _, hshBv⟩ := TcpLayerAcceptable.ok_of_spec
        (U64.ShiftLeft_IScalar_spec (x := UScalar.cast .U64 0#u32) (y := 32#i32)
          (by decide) (by decide))
      have hsh0 : sh = 0#u64 := by
        apply UScalar.eq_of_val_eq
        have hbv : sh.bv = (UScalar.cast .U64 0#u32).bv <<< (32 : Nat) := by simpa using hshBv
        have h0v : (UScalar.cast .U64 0#u32).bv.toNat = 0 :=
          show (UScalar.cast .U64 0#u32).val = 0 by scalar_tac
        change sh.bv.toNat = 0
        rw [hbv, BitVec.toNat_shiftLeft, h0v, Nat.zero_shiftLeft, Nat.zero_mod]
      rw [hsh, hsh0, Std.bind_ok]; rfl
    have hEq := (tag_of_injective ht1 (by rw [h0]; exact hZ)).2
    cases hEq
  have hStaleRow2 : sockets.tcp.TcpSockets.row_of tcp ss₂.tcp h₁ = ok (.Err ()) := by
    unfold sockets.tcp.TcpSockets.row_of
    simp only [lift, Std.bind_ok, hRef2, core.slice.Slice.get, core.slice.index.Usize.get]
    have hCast0 : UScalar.cast .Usize (0#u32) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
    dsimp only [h₁]
    rw [hCast0, hEs2Idx]; dsimp only [e2Free, eLeave]; rw [ite_eq_right ht1Nz.symm]
  have hStaleRem2 : sockets.SocketSet.remove_tcp tcp udp ss₂ h₁ = ok (.Err (), ss₂) := by
    unfold sockets.SocketSet.remove_tcp
    rw [hStaleRow2, Std.bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, Std.bind_ok]
  -- Second `add_tcp`: reuses slot 0 with generation `1 -> 2` and distinct tag `h₂.tag ≠ h₁.tag`.
  obtain ⟨s2, ab2, hRefA2, hMut2, hBack2⟩ := entriesLaw ss₂.tcp.entries
  have hs2Eq : s2 = es2 := Library.ok_inj (hRefA2.symm.trans hRef2)
  subst s2
  obtain ⟨t2, ht2⟩ : ∃ t2, sockets.tag_of ss.tcp.set 2#u32 = ok t2 := by
    unfold sockets.tag_of; simp only [lift, Std.bind_ok]
    obtain ⟨sh, hsh, _, _⟩ := TcpLayerAcceptable.ok_of_spec
      (U64.ShiftLeft_IScalar_spec (x := UScalar.cast .U64 ss.tcp.set) (y := 32#i32)
        (by decide) (by decide))
    exact ⟨_, by rw [hsh, Std.bind_ok]⟩
  have hGen2 : (1#u32 + 1#u32 : Result U32) = ok 2#u32 := by
    obtain ⟨g, hg, hgv⟩ := TcpLayerAcceptable.ok_of_spec
      (UScalar.add_spec (x := 1#u32) (y := 1#u32) (by scalar_tac))
    rw [hg]; congr 1; scalar_tac
  have hCount2Eq : cLeave = ss.tcp.count := by
    apply UScalar.eq_of_val_eq
    have hsat : cLeave.val = c1.val - (1#usize).val := by
      dsimp only [cLeave]
      change (max 0 (c1.val - (1#usize).val)) % 2 ^ UScalarTy.Usize.numBits = _
      rw [Nat.zero_max, Nat.mod_eq_of_lt]
      have := c1.hmax
      have := Nat.two_pow_pos UScalarTy.Usize.numBits
      scalar_tac
    have h1v : (1#usize : Usize).val = 1 := rfl
    omega
  have hRows2 : sockets.tcp.TcpSockets.rows tcp ss₂.tcp = ok rows := by
    unfold sockets.tcp.TcpSockets.rows fictionet_layer_tcp.Tcp.memory
    rw [Std.bind_ok]
    exact hRowsHost2
  let e3 : sockets.TcpEntry := { sockets.TcpEntry.EMPTY with tag := t2, generation := 2#u32, state := .Named }
  let es3 : Slice sockets.TcpEntry := es2.set_opt 0#usize (some e3)
  let h₂ : sockets.TcpHandle := { tag := t2, row := 0#u32 }
  let ss₃ : Socks := { ss₂ with tcp := { ss₂.tcp with entries := ab2 es3, count := c1 } }
  have hAdd2 : sockets.SocketSet.add_tcp tcp udp ss₂ = ok (.Ok h₂, ss₃) := by
    unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add
    rw [hRows2, Std.bind_ok, sockets.tcp.TcpSockets.add_loop.eq_def]
    rw [ite_eq_left h0LtRows, hMut2, Std.bind_ok, Std.uncurry_apply_pair]
    simp only [core.slice.Slice.get_mut, Std.bind_ok, Std.uncurry_apply_pair]
    rw [hEs2Idx]
    dsimp only
    dsimp only [e2Free, eLeave, e1, ss₂, ts2, tsLeave, ss₁]
    rw [hCount2Eq, Std.bind_ok, ite_eq_left rfl, ite_eq_left (by decide), hGen2, Std.bind_ok,
      ht2, Std.bind_ok, hc1, Std.bind_ok, hRowU32, Std.bind_ok]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
    rfl
  have hEs3Len : es3.length = es2.length := by simp [es3, Slice.set_opt, Slice.length]
  have hRef3 : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss₃.tcp.entries = ok es3 :=
    hBack2 es3 hEs3Len
  have h0Len2 : 0 < es2.val.length := by
    have : es2.val.length = esLeave.val.length := hEs2Len; omega
  have hEs3Idx : es3[0#usize]? = some e3 := by
    simp [es3, list_set_opt_some_srv, h0Len2]
  have hTagNe : t2 ≠ t1 := tag_of_ne_of_gen_ne (by decide) ht2 ht1
  have hStaleRow3 : sockets.tcp.TcpSockets.row_of tcp ss₃.tcp h₁ = ok (.Err ()) := by
    unfold sockets.tcp.TcpSockets.row_of
    simp only [lift, Std.bind_ok, hRef3, core.slice.Slice.get, core.slice.index.Usize.get]
    have hCast0 : UScalar.cast .Usize (0#u32) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
    dsimp only [h₁]
    rw [hCast0, hEs3Idx]; dsimp only [e3]; rw [ite_eq_right hTagNe]
  have hFreshRow3 : sockets.tcp.TcpSockets.row_of tcp ss₃.tcp h₂ = ok (.Ok 0#usize) := by
    unfold sockets.tcp.TcpSockets.row_of
    simp only [lift, Std.bind_ok, hRef3, core.slice.Slice.get, core.slice.index.Usize.get]
    have hCast0 : UScalar.cast .Usize (0#u32) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
    dsimp only [h₂]
    rw [hCast0, hEs3Idx]; simp [e3]
  exact ⟨h₁, ss₁, ss₂, h₂, ss₃, hAdd1, rfl, ht1, hRowOf1, hRem1, hStaleRow2, hStaleRem2,
    hAdd2, rfl, ht2, hTagNe, hStaleRow3, hFreshRow3⟩


end HandleReuseAndNegativeChecks

#print axioms standard_arena_mtu_eq
#print axioms standard_arena_ip_layer_some
#print axioms standard_arena_interface_new_mtu_le
#print axioms small_1024_data
#print axioms small_arena_1024_mtu_eq
#print axioms small_arena_1024_ip_layer_none
#print axioms tag_of_injective
#print axioms tag_of_ne_of_gen_ne
#print axioms tag_of_ne_of_set_ne
#print axioms tcp_handle_reuse_generation_and_stale_rejected

end StackGlue.Poll
