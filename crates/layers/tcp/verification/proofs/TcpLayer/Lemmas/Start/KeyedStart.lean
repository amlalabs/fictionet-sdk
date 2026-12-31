import TcpLayer.Lemmas.Start.SetCookieKey
import TcpLayer.Step.RowsInvPlus.StartAndSlot
import TcpLayer.Effect.Cookie.SentAt
import TcpLayer.Effect.Tcp.SetDeviceMtu

/-! # The carried relation at the start, at any cookie key

The net starts a TCP layer with `Tcp::new` and, when its configuration has a
SYN cookie key, installs it at once with `Tcp::set_cookie_key`
(`crates/net/src/socket/tcp/member.rs`). `InstallsCookieKey mem s₀ s₁ cookieKey`
says `s₁` is the host after that: `s₀` itself without a key, and
`set_cookie_key`'s answer with one.

`tcp_new_inv_plus_keyed`: the carried relation (`TcpTopInvPlus`) holds of
that host and the empty log at the key it installed, whatever the key. With
no key it is `tcp_new_inv_plus`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpProtoSpec.HostCalls (tcpHostConfig)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopStart

variable {M Bf Rn Rw Ow : Type}

/-- The host `s₁` the net starts from `s₀ = Tcp::new …`: `s₀` when there is
no cookie key, else what `Tcp::set_cookie_key` answers for the key. -/
def InstallsCookieKey (mem : memory.Memory M Bf Rn Rw Ow) (s₀ s₁ : Tcp M Bf Rn Rw Ow) :
    Option TcpCookieKey → Prop
  | none => s₁ = s₀
  | some k => Tcp.set_cookie_key mem s₀ { seed := k } = ok s₁

/-- The host `InstallsCookieKey` names is `s₀` with the key's codec, once `s₀`
has none sent and no key. -/
theorem installs_eq {mem : memory.Memory M Bf Rn Rw Ow} {s₀ s₁ : Tcp M Bf Rn Rw Ow}
    {cookieKey : Option TcpCookieKey} (h : InstallsCookieKey mem s₀ s₁ cookieKey)
    (noKey : s₀.cookies = none) (noSent : s₀.cookieSentAt = none) :
    s₁ = { s₀ with cookies := tcpCodecs cookieKey } := by
  cases cookieKey with
  | none =>
    have same : s₁ = s₀ := h
    rw [same]
    cases s₀
    simp only at noKey
    subst noKey
    rfl
  | some k =>
    have run : Tcp.set_cookie_key mem s₀ { seed := k } = ok s₁ := h
    rw [TcpEffect.set_cookie_key_eq] at run
    cases Library.ok_inj run
    unfold TcpEffect.keyed
    rw [← noSent]
    rfl

/-- **The start, carried, at any key and device MTU.** After `Tcp::new`, the
key's installation and `Tcp::set_device_mtu` (the stack puts TCP on its
device before any call), the carried relation holds of the empty log at that
key and device MTU. -/
theorem tcp_new_inv_plus_keyed (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ s₁ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) (installed : InstallsCookieKey mem s₀ s₁ cookieKey)
    (s₂ : Tcp M Bf Rn Rw Ow) (onDevice : Tcp.set_device_mtu mem s₁ deviceMtu = ok s₂)
    (range : deviceMtu = 0#u32 ∨ (68 ≤ deviceMtu.val ∧ deviceMtu.val ≤ 65535)) :
    TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ (tcpHostConfig mem config arenas.rows) key cookieKey deviceMtu s₂ [] [] := by
  obtain ⟨H, -, noKey, noSent, -, settled⟩ :=
    tcp_new_inv_keyed_with_planning_flight mem hBuf hRuns hRows hOwed config arenas key s₀ start
      cookieKey deviceMtu range
  have put : s₂ = { s₁ with device_mtu := deviceMtu } := by
    rw [TcpEffect.Tcp.set_device_mtu_eq] at onDevice
    exact (Library.ok_inj onDevice).symm
  rw [put, installs_eq installed noKey noSent]
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact ⟨H.kept, H.clock_inv, H.host_queue,
    ⟨cs, reads, ⟨rows, recordsInv_of_empty rows settled⟩, notBefore, due⟩, H.only_logged, H.opened⟩

#print axioms tcp_new_inv_plus_keyed

end TcpLayerTopStart
