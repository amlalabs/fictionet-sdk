import LayerUdpAcceptance.Base
import UdpLayer.Inv.Sim
import UdpLayer.Record.Build.Arenas
import UdpLayer.Record.Build.BootstrapMode
import UdpLayer.Record.Build.Config
import UdpLayer.Record.Build.HostConfig
import UdpLayer.Record.Build.Layout
import UdpLayer.Record.Build.Memory
import UdpLayer.Record.Build.Queue
import UdpLayer.Record.Build.Socket
import UdpLayer.Record.Build.Udp
import UdpLayer.Effect.SocketClose
import UdpLayer.Effect.QueueClear

/-! # RFC acceptance of the UDP layer: `net`'s default configuration

The layer `Udp.new` builds on `net`'s default UDP configuration, which
`udp_meets_rfc` is checked on (`LayerUdpAcceptance.lean`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

namespace UdpLayerAcceptance

/-- An empty receive/send queue with `net`'s real benchmark sizes:
8 `Meta` entries and an 8192-octet payload buffer (`tools/bench/net/benches/phases.rs:185-189`,
`tools/bench/net/benches/against.rs:214-218`). -/
def netQueue8192 : Queue (Slice Meta) (Slice U8) :=
  (UdpBuild.queue (Slice.from (List.replicate 8 Meta.EMPTY) (by rw [List.length_replicate]; scalar_tac)) (Slice.from (List.replicate 8192 0#u8) (by rw [List.length_replicate]; scalar_tac)))

/-- An unbound socket with `net`'s real 8-entry, 8192-byte rx and tx queues. -/
def sock0 : Sock := UdpBuild.socket 0#u16 netQueue8192 netQueue8192

/-- The same socket bound to port 53 on every local address. -/
def sock53Top : Sock := UdpBuild.socket 53#u16 netQueue8192 netQueue8192 (checked4 := .Held)

/-- The socket as `Socket::bind` leaves it, before its sources are checked. -/
def sock53Bound : Sock := UdpBuild.socket 53#u16 netQueue8192 netQueue8192

/-- The `Memory` dictionary on `oneRow` and slices. -/
def memOne : memory.Memory Unit (Slice Meta) (Slice U8) (Option Sock) Ads :=
  (UdpBuild.memoryDict (refS Meta) (mutS Meta) (refS U8) (mutS U8) oneRow listAd)

/-- `net`'s real default UDP queue configuration: 1 socket, 8 `Meta` entries,
8192-octet payload buffers. -/
def defaultConfig : memory.Config := UdpBuild.config 1#usize 8#usize 8192#usize

/-- `net`'s real default UDP host configuration: IPv4 source `10.0.0.1`
(`0x0a000001`), no IPv6 source, `MMS_S = 1480/1460` (MTU 1500), the ephemeral
ports' key all zero. -/
def defaultHost : memory.HostConfig := UdpBuild.hostConfig 167772161#u32 0#u128 1480#usize 1460#usize

/-- One-row arena holding the unbound socket `sock0`. -/
def defaultArenas : memory.Arenas Unit (Slice Meta) (Slice U8) (Option Sock) Ads := UdpBuild.arenas (some sock0) noAddrs

/-- The initial empty UDP layer built by `Udp.new` on `defaultConfig`,
`defaultHost`, `defaultArenas`. -/
def initLayer : Udp Unit (Slice Meta) (Slice U8) (Option Sock) Ads :=
  (UdpBuild.udp (some sock0) noAddrs 1480#usize 1460#usize (source4 := 167772161#u32))

/-- The layer after binding socket 0 to port 53 on every local address. -/
def bound53Layer : Udp Unit (Slice Meta) (Slice U8) (Option Sock) Ads :=
  (UdpBuild.udp (some sock53Top) noAddrs 1480#usize 1460#usize (source4 := 167772161#u32))

theorem oneRow_ok : (UdpLayerSim.RowsOk oneRow) := by
  refine ⟨RowsLaw.of_chain _ oneRow_law, ?_, ?_⟩
  · intro t n i hn hle
    simp only [oneRow, Result.ok.injEq] at hn ⊢
    subst hn
    have hne : i ≠ 0#usize := fun h => by subst h; simp at hle
    simp [hne]
  · intro t i back h
    simp only [oneRow, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    by_cases hi : i = 0#usize
    · subst hi; simp at h1 ⊢; exact h1.symm
    · simp [hi]

theorem oneRow_lawful : Machines.Storage.RowsLawful oneRow :=
  ⟨oneRow_law.1, oneRow_law.2, oneRow_ok.past, oneRow_ok.none_back⟩

theorem init_g4 : group4 167772161#u32 = ok false := by
  obtain ⟨g, hg, hgv⟩ := group4_spec (167772161#u32)
  have hg' : g = false := by
    cases g
    · rfl
    · exact absurd (hgv.1 rfl) (by decide)
  rw [hg, hg']

theorem init_g6 : group6 0#u128 = ok false := by
  obtain ⟨g, hg, hgv⟩ := group6_spec (0#u128)
  have hg' : g = false := by
    cases g
    · rfl
    · exact absurd (hgv.1 rfl) (by decide)
  rw [hg, hg']

/-- `Udp.new` accepts `net`'s real default configuration and builds `initLayer`. -/
theorem udp_new_net_default :
    Udp.new memOne defaultConfig defaultHost defaultArenas = ok (some initLayer) := by
  have h21 : (2#usize : Usize) * 1#usize = ok 2#usize := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec' (Usize.mul_spec (x := 2#usize) (y := 1#usize) (by scalar_tac))
    have : z = 2#usize := UScalar.eq_of_val_eq (by simpa using hzv)
    rwa [this] at hz
  have h28 : (2#usize : Usize) * 8#usize = ok 16#usize := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec' (Usize.mul_spec (x := 2#usize) (y := 8#usize) (by scalar_tac))
    have : z = 16#usize := UScalar.eq_of_val_eq (by simpa using hzv)
    rwa [this] at hz
  have h2p : (2#usize : Usize) * 8192#usize = ok 16384#usize := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec' (Usize.mul_spec (x := 2#usize) (y := 8192#usize) (by scalar_tac))
    have : z = 16384#usize := UScalar.eq_of_val_eq (by simpa using hzv)
    rwa [this] at hz
  have hlay : memory.layout defaultConfig =
      ok (UdpBuild.layout 1#usize 8#usize 8192#usize 16#usize 16384#usize) := by
    unfold memory.layout defaultConfig
    simp only [h21, h28, h2p, bind_ok]
  have h01 : (0#usize : Usize) + 1#usize = ok 1#usize := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec' (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have : z = 1#usize := UScalar.eq_of_val_eq (by simpa using hzv)
    rwa [this] at hz
  obtain ⟨half, hhalf, hhalfv⟩ :=
    ok_of_spec' (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
  have hhalf_ge : 8192 ≤ half.val := by
    have hmx : 4294967295 ≤ Usize.max := by scalar_tac
    have hm : core.num.Usize.MAX.val = Usize.max := by scalar_tac
    have h2 : (2#usize).val = 2 := rfl
    rw [hhalfv, hm, h2]; omega
  have hlt01 : (0#usize : Usize) < 1#usize := by decide
  have hnlt11 : ¬ ((1#usize : Usize) < 1#usize) := by decide
  have hqf1 : memory.queues_fit_loop (refS Meta) (refS U8) oneRow (some sock0)
      (UdpBuild.layout 1#usize 8#usize 8192#usize 16#usize 16384#usize) half 1#usize 1#usize = ok true := by
    rw [memory.queues_fit_loop]
    simp only [hnlt11, ↓reduceIte]
  have hqf0 : memory.queues_fit_loop (refS Meta) (refS U8) oneRow (some sock0)
      (UdpBuild.layout 1#usize 8#usize 8192#usize 16#usize 16384#usize) half 1#usize 0#usize = ok true := by
    rw [memory.queues_fit_loop]
    simp only [hlt01, ↓reduceIte]
    have hrow : oneRow.row (some sock0) 0#usize = ok (some sock0) := rfl
    have hm : (refS Meta).as_ref sock0.rx.meta = ok sock0.rx.meta := rfl
    have hp : (refS U8).as_ref sock0.rx.payload = ok sock0.rx.payload := rfl
    rw [hrow, bind_ok]
    change (do
      let s ← (refS Meta).as_ref sock0.rx.meta
      let rx_m := Slice.len s
      let s1 ← (refS Meta).as_ref sock0.tx.meta
      let tx_m := Slice.len s1
      let s2 ← (refS U8).as_ref sock0.rx.payload
      let rx_p := Slice.len s2
      let s3 ← (refS U8).as_ref sock0.tx.payload
      let tx_p := Slice.len s3
      if (rx_m < 8#usize) || (rx_m > half) then ok false
      else if (tx_m < 8#usize) || (tx_m > half) then ok false
      else if (rx_p < 8192#usize) || (rx_p > half) then ok false
      else if (tx_p < 8192#usize) || (tx_p > half) then ok false
      else do
        let at1 ← 0#usize + 1#usize
        memory.queues_fit_loop (refS Meta) (refS U8) oneRow (some sock0)
          (UdpBuild.layout 1#usize 8#usize 8192#usize 16#usize 16384#usize) half 1#usize at1) = ok true
    have hmlen : (Slice.len netQueue8192.meta).val = 8 := by
      simp only [Slice.len, netQueue8192, Slice.from_val, List.length_replicate]
      rfl
    have hplen : (Slice.len netQueue8192.payload).val = 8192 := by
      simp only [Slice.len, netQueue8192, Slice.from_val, List.length_replicate]
      rfl
    have hc1f : ((Slice.len netQueue8192.meta < 8#usize) || (Slice.len netQueue8192.meta > half)) = false := by
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      exact ⟨by show ¬ (Slice.len netQueue8192.meta).val < 8; omega,
             by show ¬ half.val < (Slice.len netQueue8192.meta).val; omega⟩
    have hc2f : ((Slice.len netQueue8192.payload < 8192#usize) || (Slice.len netQueue8192.payload > half)) = false := by
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      exact ⟨by show ¬ (Slice.len netQueue8192.payload).val < 8192; omega,
             by show ¬ half.val < (Slice.len netQueue8192.payload).val; omega⟩
    simp only [refS, bind_ok, sock0, hc1f, hc2f, Bool.false_eq_true, ↓reduceIte, h01]
    exact hqf1
  have hqf : memory.queues_fit (refS Meta) (mutS Meta) (refS U8) (mutS U8) oneRow (some sock0)
      (UdpBuild.layout 1#usize 8#usize 8192#usize 16#usize 16384#usize) = ok true := by
    unfold memory.queues_fit
    rw [hhalf, bind_ok, show oneRow.count (some sock0) = ok 1#usize from rfl, bind_ok]
    exact hqf0
  have hnl1 : Udp.new_loop memOne 1#usize (some sock0) 1#usize = ok (some sock0) := by
    rw [Udp.new_loop]
    simp only [hnlt11, ↓reduceIte]
  have hnl0 : Udp.new_loop memOne 1#usize (some sock0) 0#usize = ok (some sock0) := by
    rw [Udp.new_loop]
    simp only [hlt01, ↓reduceIte]
    have hrm : memOne.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut (some sock0) 0#usize =
        ok (some sock0, fun o => o) := rfl
    have hcl : Socket.close (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock0 = ok sock0 := by
      rw [UdpQueue.close_eq]
      rfl
    have hclr : Queue.clear (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock0.tx = ok sock0.tx := by
      rw [UdpQueue.clear_eq]
      rfl
    rw [hrm, bind_ok]
    show (do
      let rows1 ← (do
        let row1 ← Socket.close (refS Meta) (mutS Meta) (refS U8) (mutS U8) sock0
        let q ← Queue.clear (refS Meta) (mutS Meta) (refS U8) (mutS U8) row1.tx
        ok (some { row1 with deferred := false, tx := q, wait_v6 := .None }))
      let at1 ← 0#usize + 1#usize
      Udp.new_loop memOne 1#usize rows1 at1) = ok (some sock0)
    rw [hcl, bind_ok, hclr, bind_ok, bind_ok, h01, bind_ok]
    exact hnl1
  unfold Udp.new
  have hcfg : ((defaultConfig.entries = 0#usize) || (defaultConfig.payload_bytes < MIN_RECEIVE_BUFFER)) = false := by
    unfold defaultConfig MIN_RECEIVE_BUFFER
    decide
  simp only [hcfg, Bool.false_eq_true, ↓reduceIte, defaultHost, defaultArenas, init_g4, init_g6, hlay, bind_ok]
  have hreads : UdpEffect.ReadsAs memOne.AddressListInst noAddrs noAddrs := noAddrs_reads
  rw [UdpEffect.any_group_eq hreads, bind_ok, hreads.any_ip, bind_ok]
  simp only [show UdpEffect.anyGroupOf noAddrs = false by simp [UdpEffect.anyGroupOf, noAddrs],
    show noAddrs.any_ip = false from rfl, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hc0 : memOne.fictionet_corelayerRowsSelf_RowsSocketInst.count (some sock0) = ok 1#usize := rfl
  have hcnt_ok : ¬ ((1#usize : Usize) < 1#usize) := by decide
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hc0, bind_ok, hcnt_ok]
  rw [show memory.queues_fit memOne.coreconvertAsRefSelf_MetaSliceMetaInst
      memOne.coreconvertAsMutSelf_MetaSliceMetaInst memOne.coreconvertAsRefSelf_PayloadSliceU8Inst
      memOne.coreconvertAsMutSelf_PayloadSliceU8Inst memOne.fictionet_corelayerRowsSelf_RowsSocketInst
      (some sock0) (UdpBuild.layout 1#usize 8#usize 8192#usize 16#usize 16384#usize) = ok true from hqf]
  have hs4 : source4_of memOne.AddressListInst 167772161#u32 noAddrs = ok 167772161#u32 := by
    rw [UdpEffect.source4_of_eq hreads]; simp [UdpEffect.source4Of]
  have bootstrap : BootstrapMode.configured memOne = ok (UdpBuild.bootstrapMode .Off) := by
    unfold BootstrapMode.configured
    change ((ok Bootstrap.Off : Result Bootstrap) >>= fun b => ok ((UdpBuild.bootstrapMode b) : BootstrapMode Unit)) = _
    simp only [Bind.bind, bind_ok]
  simp only [bind_ok, ↓reduceIte, hnl0, hs4, bootstrap]
  rfl

/-- Check B2 witness: `Udp.new` accepts `net`'s real default 8192-byte
configuration (closed configuration, proved on the foundations). -/
theorem udp_starts_net_default :
    ∃ s, Udp.new memOne defaultConfig defaultHost defaultArenas = ok (some s) :=
  ⟨initLayer, udp_new_net_default⟩

#print axioms udp_starts_net_default

end UdpLayerAcceptance
