import TcpLayer.Lemmas.Start.TcpNewInv
import TcpLayer.Effect.Tcp.SetCookieKey
import TcpLayer.Effect.Cookie.SentAt

/-! # The start with a cookie key installed

The net installs the host's SYN cookie key right after `Tcp::new`
(`Tcp::set_cookie_key`), before any call. The relation then holds at that key:
the host's codec is the key's (`cookie_key_sync`), no cookie has been sent, and
the empty log reads the same under the key's cookie tag.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopStart

variable {M Bf Rn Rw Ow : Type}

/-- **`Tcp::set_cookie_key` on a new host.** The call installs the codec of `ck`
and the host satisfies the empty-trace relation at the key `ck.seed`. -/
theorem tcp_set_cookie_key_inv
    (mem : memory.Memory M Bf Rn Rw Ow)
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
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (ck : fictionet_core.entropy.CookieKey) :
    Tcp.set_cookie_key mem s₀ ck = ok (TcpEffect.keyed s₀ ck) ∧
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key (some ck.seed)
        (TcpEffect.keyed s₀ ck) [] [] := by
  obtain ⟨host, -, -, noSent⟩ :=
    tcp_new_inv_keyed_with_planning_flight mem hBuf hRuns hRows hOwed config arenas key s₀ start
      (some ck.seed)
  refine ⟨TcpEffect.set_cookie_key_eq mem s₀ ck, ?_⟩
  have same : TcpEffect.keyed s₀ ck = { s₀ with cookies := tcpCodecs (some ck.seed) } := by
    unfold TcpEffect.keyed
    rw [← (Tcp.cookieSentAt_none_iff s₀).mp noSent]
    rfl
  rw [same]
  exact host

#print axioms tcp_set_cookie_key_inv
end TcpLayerTopStart
