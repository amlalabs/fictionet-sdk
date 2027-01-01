import LayerUdpAcceptance.Base
import UdpLayer.Lemmas.Rfc.Copy
import DatagramsInterface.Effect.LeadingNone
import UdpLayer.Effect.SourceOk
import UdpLayer.Record.Build.Queue
import UdpLayer.Record.Build.Meta
import UdpLayer.Record.Build.Socket
import UdpLayer.Record.Build.Udp

/-! # RFC acceptance of the UDP layer: the worked datagram to send

The worked datagram queued on a socket bound to port 1234, and the facts
`send_rfc` asks of it (`LayerUdpAcceptance.lean`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

namespace UdpLayerAcceptance

/-- The worked datagram queued to send: to 198.51.100.2 port 53, from
192.0.2.1, three octets of data at the start of the queue's octets. -/
def exMeta : Meta := UdpBuild.queueMeta src4 dst4 53#u16 0#usize 3#usize (.Outbound 1234#u16 .Unchecked 0#u8 none .Want .NONE)

def exTx : Queue (Slice Meta) (Slice U8) :=
  (UdpBuild.queue (sl [exMeta]) (sl [97#u8, 98#u8, 99#u8]) (len := 1#usize) (tail := 3#usize))

/-- A socket bound to port 1234 with the datagram queued. -/
def sock1234 : Sock := UdpBuild.socket 1234#u16 emptyTx exTx

/-- The interface's IPv4 address is 192.0.2.1. -/
def sendLayer : Udp Unit (Slice Meta) (Slice U8) (Option Sock) Ads :=
  (UdpBuild.udp (some sock1234) noAddrs (chosen := 0#usize) (source4 := 3221225985#u32))

theorem send_queues : ∀ i s, i.val < (1#usize).val → oneRow.row sendLayer.rows i = ok (some s) →
    s.waiting = 0#usize ∧ (txInv (refS Meta) (refS U8) s.tx) := by
  intro i s hi hrow
  obtain ⟨-, hs⟩ := oneRow_some hi hrow
  simp only [sendLayer, Option.some.injEq] at hs
  subst hs
  refine ⟨rfl, fun met pay hm hp => ?_⟩
  simp only [refS, Result.ok.injEq] at hm hp
  subst hm hp
  refine ⟨by simp [sock1234, exTx, sl, Slice.length], fun _ => by
    simp [sock1234, exTx, sl, Slice.length], fun k hk m hmm => ?_⟩
  simp only [sock1234, exTx] at hk
  have hk0 : k = 0 := by simpa using hk
  subst hk0
  simp [sock1234, exTx, sl, Slice.length] at hmm
  subst hmm
  simp [exMeta, sock1234, exTx, sl, Slice.length, DatagramsEffect.none_len, dst4, Udp.Host.Address.isV4, Udp.Host.lengthLimit, Udp.headerLen]

/-- The worked datagram may be sent: its source is the interface's address. -/
theorem ex_source_ok :
    source_ok exMeta.local exMeta.remote sendLayer.source4 sendLayer.source6 =
      ok true := by
  obtain ⟨g, hg, hgv⟩ := group4_spec (3221225985#u32)
  have hg' : g = false := by
    cases g
    · rfl
    · exact absurd (hgv.1 rfl) (by decide)
  have hn : core.num.U32.from_be_bytes (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8]) =
      3221225985#u32 := by
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u32_from_be_bytes]
    decide
  obtain ⟨b, run, passes⟩ := UdpEffect.source_ok_v4
    (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8])
    (Std.Array.make 4#usize [198#u8, 51#u8, 100#u8, 2#u8]) 3221225985#u32 sendLayer.source6
  exact run.trans (congrArg ok (passes.2 ⟨by decide, by rw [hg, hg'], Or.inr hn⟩))

/-- A datagram from port 1234 starts with octet 4. -/
theorem layout_head (d : Udp.Datagram) (x : Nat) (h : d.srcPort = 1234) :
    ∃ rest, Udp.layout d x = 4 :: rest := by
  refine ⟨210 :: (Udp.beBytes 2 d.dstPort ++ Udp.beBytes 2 (Udp.headerLen + d.data.length) ++
    Udp.beBytes 2 x ++ d.data), ?_⟩
  simp only [Udp.layout, h]
  rfl

/-- Zeros are never a datagram from port 1234. -/
theorem zeros_not (n : Nat) (rest : List UInt8) :
    octs (List.replicate n 0#u8) ≠ 4 :: rest := by
  intro h
  cases n with
  | zero => simp at h
  | succ k =>
    simp only [List.replicate_succ, List.map_cons, List.cons.injEq] at h
    exact absurd h.1 (by decide)

theorem no_zeros (n : Nat) (d : Udp.Datagram) (x : Nat)
    (h : octs (List.replicate n 0#u8) = Udp.layout d x) (hs : d.srcPort = 1234) : False := by
  obtain ⟨rest, hrest⟩ := layout_head d x hs
  rw [hrest] at h
  exact zeros_not _ _ h

/-- `sendLayer`'s address set and its queued datagram's source: no other
address, and the worked datagram goes from the interface's address. -/
theorem send_addrs : ∃ v4 v6, listAd.ipv4 sendLayer.addresses = ok v4 ∧
    listAd.ipv6 sendLayer.addresses = ok v6 ∧
    (∀ x ∈ v4.val, group4 x = ok false ∧ (sendLayer.source4 = 0#u32 → x = 0#u32)) ∧
    (∀ x ∈ v6.val, group6 x = ok false) ∧
    ∀ i s met m, i.val < (1#usize).val → oneRow.row sendLayer.rows i = ok (some s) →
      s.tx.len ≠ 0#usize → (refS Meta).as_ref s.tx.meta = ok met → met.val[s.tx.start.val]? = some m →
      ((∃ sp tos hl df opts, m.entry = .Outbound sp .Unspecified tos hl df opts ∨
          m.entry = .Outbound sp .Revoked tos hl df opts) ∧ Bootstrap.Off = .Acquiring) ∨
      source_ok m.local m.remote sendLayer.source4 sendLayer.source6 = ok true ∨
        (match (generalizing := false) m.local, m.remote with
          | .V4 u, .V4 _ =>
              core.num.U32.from_be_bytes u ≠ 0#u32 ∧ core.num.U32.from_be_bytes u ∈ v4.val
          | .V6 u, .V6 _ =>
              core.num.U128.from_be_bytes u ≠ 0#u128 ∧ core.num.U128.from_be_bytes u ∈ v6.val
          | _, _ => False) := by
  obtain ⟨v4, v6, hv4, hv6, h4, h6⟩ := noAddrs_ok sendLayer.source4
  refine ⟨v4, v6, hv4, hv6, h4, h6, fun i s met m hi hrow _ hmet hmm => Or.inr (Or.inl ?_)⟩
  obtain ⟨-, hs⟩ := oneRow_some hi hrow
  simp only [sendLayer, Option.some.injEq] at hs
  subst hs
  simp only [refS, Result.ok.injEq, sock1234, exTx] at hmet
  subst hmet
  have hm1 : m = exMeta := by
    have := List.mem_of_getElem? hmm
    simpa [sl] using this
  subst hm1
  exact ex_source_ok

end UdpLayerAcceptance
