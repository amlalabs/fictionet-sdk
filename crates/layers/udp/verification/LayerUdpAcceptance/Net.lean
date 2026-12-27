import LayerUdpAcceptance.Base
import UdpLayer.Inv.Sim
import UdpLayer.Record.Build.Arenas
import UdpLayer.Record.Build.BootstrapMode
import UdpLayer.Record.Build.Config
import UdpLayer.Record.Build.HostConfig
import UdpLayer.Record.Build.Memory
import UdpLayer.Record.Build.Queue
import UdpLayer.Record.Build.Socket
import UdpLayer.Record.Build.Udp
import UdpLayer.Lemmas.Sim.New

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
  (UdpBuild.udp (some sock0) noAddrs 1480#usize 1460#usize (source4 := 167772161#u32) (config := defaultConfig))

/-- The layer after binding socket 0 to port 53 on every local address. -/
def bound53Layer : Udp Unit (Slice Meta) (Slice U8) (Option Sock) Ads :=
  (UdpBuild.udp (some sock53Top) noAddrs 1480#usize 1460#usize (source4 := 167772161#u32) (config := defaultConfig))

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
  have metas : netQueue8192.meta.length = 8 := by
    simp only [netQueue8192, Slice.length, Slice.from_val, List.length_replicate]
  have octets : netQueue8192.payload.length = 8192 := by
    simp only [netQueue8192, Slice.length, Slice.from_val, List.length_replicate]
  have room : 32768 ≤ Usize.max := by scalar_tac
  obtain ⟨s, run⟩ := UdpLayerSim.new_answers memOne (config := defaultConfig) (host := defaultHost)
    (arenas := defaultArenas) (b := .Off) (ad := noAddrs) (n := 1#usize) oneRow_ok
    { entries := by decide
      payload := by decide
      entries_total := by change 2 * 1 * 8 < _; omega
      payload_total := by change 2 * 1 * 8192 < _; omega
      source4 := fun _ => init_g4
      source6 := fun _ => init_g6
      addresses := noAddrs_reads
      no_group := by simp [UdpEffect.anyGroupOf, noAddrs]
      any_ip := rfl
      count := rfl
      sockets := Nat.le_refl _
      populated := fun i inside => by
        obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (by
          have : i.val < 1 := inside
          change i.val = 0; omega)
        exact ⟨sock0, rfl⟩
      queues := fun i sock inside read => by
        obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (by
          have : i.val < 1 := inside
          change i.val = 0; omega)
        obtain rfl := Option.some.inj (Library.ok_inj read)
        refine ⟨⟨netQueue8192.meta, netQueue8192.payload, netQueue8192.meta, netQueue8192.payload⟩,
          { rx_meta := rfl, rx_payload := rfl, tx_meta := rfl, tx_payload := rfl
            rx_entries := metas, tx_entries := metas
            rx_bytes := octets, tx_bytes := octets
            rx_meta_half := by rw [metas]; omega
            tx_meta_half := by rw [metas]; omega
            rx_payload_half := by rw [octets]; omega
            tx_payload_half := by rw [octets]; omega }⟩
      mode := rfl }
  obtain ⟨b, ad, n, takes, state⟩ := UdpLayerSim.new_start memOne run
  obtain rfl := Library.ok_inj takes.mode
  obtain rfl := Library.ok_inj takes.count
  have source : UdpEffect.source4Of 167772161#u32 ad = 167772161#u32 :=
    (UdpLayerSim.source4Of_spec 167772161#u32 ad).1 (by decide)
  have rows : s.rows = some sock0 :=
    Library.ok_inj (((state.rows oneRow_ok).closed 0#usize (by decide)).2 sock0 rfl)
  have fields := state.fields
  rw [rows] at fields
  rw [run, fields]
  change ok (some (UdpBuild.udp (some sock0) noAddrs 1480#usize 1460#usize
    (source4 := UdpEffect.source4Of 167772161#u32 ad) (config := defaultConfig))) = _
  rw [source]
  rfl

/-- Check B2 witness: `Udp.new` accepts `net`'s real default 8192-byte
configuration (closed configuration, proved on the foundations). -/
theorem udp_starts_net_default :
    ∃ s, Udp.new memOne defaultConfig defaultHost defaultArenas = ok (some s) :=
  ⟨initLayer, udp_new_net_default⟩

#print axioms udp_starts_net_default

end UdpLayerAcceptance
