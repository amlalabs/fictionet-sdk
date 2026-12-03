import TcpLayerTopTimersTickTake
import TcpLayerTopCloseArriveUntaken
import TcpLayerTopCloseArriveReopenRfc
import TcpLayerHost
import TcpLayerCalls

/-! # Phase 3 (close): shared arrival bridge lemmas (`TcpLayerTopCloseArriveCommon`)

Reusable across all Phase 3 live-row arrival cases (`Reopen`, `TimeWait`,
`Closing`/`LastAck`, `OpenFin`):
* `checksumOk_netSwap` & `received_netSwap`: `TcpProtoSpec.checksumOk` and
  `Received` are invariant under swapping local/remote addresses (`netSwap`).
* `decode_received_ok_spec_facts`: lifts the runtime receive decoder result
  through the checked option summary to a `TcpProtoSpec.Segment` `segSpec`
  with `Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec)`,
  `hdrOf decoded.fields = segSpec.header`, `Rep decoded.options segSpec.options`,
  and exact `arrive.Seg` field equalities.
* `below_transport_exact`: exact `SegmentIn` formula for
  `tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))`,
  matching `ce_of_spec` and `TcpLayerHost.syn_ignored_rfc`.
* `ends_of_eq_row_ends` & `network_of_row_pair`: connects incoming `net` and
  ports to `row.ends` and `network inc.pair = some (netSwap (TcpSegmentRfc.netOf net))`.
* `timeWait_send_clean`: on any `TimeWait` row under `TcpTopRel`,
  `row.send.una = row.send.max`, `row.send.next = row.send.una`,
  `row.send_buffer.len = 0#usize`, `row.keep_alive_at = seq.FAR`,
  `row.timers.idle = row.user_timeout_at`, `row.recv.fin = true`, and
  `le32 (sndState inc.agreed inc.proto).una (sndState inc.agreed inc.proto).nxt = true`.
* `tick_timeWait_live_spec`, `heard_timeWait_live_spec`, and
  `tick_row_for_take_timeWait_live_spec`: execute `output.Conn.tick`,
  `alive.Conn.heard`, and `Tcp.tick_row_for_take` on any live `TimeWait` row
  (`isTimeWaitDue = false`, `user_timeout_at` not due).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveUntaken TcpLayerTopCloseArriveReopenRfc
open TcpLayerTopCloseHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveCommon

/-- A TIME-WAIT arrival consumed by the native host, with its event batch. -/
def TimeWaitTaken {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow Ls) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  let form := tcpHostForm config.receive_bytes key
  ∃ final es, (tcpTakes mem).arrive s now b = ok (.Done, final) ∧
    TcpTopRel mem laws config key final (l ++ es) (h ++ [.below b]) ∧
    form.At (form.clock l now) es ∧ OnTime form l es (form.clock l now) (form.clock l now)

theorem TimeWaitTaken.toArriveObl {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (taken : TimeWaitTaken mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b := by
  obtain ⟨final, es, run, related, atTime, onTime⟩ := taken
  exact ⟨.Done, final, run, trivial,
    Or.inl ⟨es, related, atTime, onTime, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

/-- A TIME-WAIT arrival consumed by the native host, with its event batch and the
records step from the witness `cs` it was proved at. -/
def TimeWaitTakenRecords {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow Ls) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  let form := tcpHostForm config.receive_bytes key
  ∃ final es, (tcpTakes mem).arrive s now b = ok (.Done, final) ∧
    TcpTopRel mem laws config key final (l ++ es) (h ++ [.below b]) ∧
    TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs final (l ++ es) ∧
    form.At (form.clock l now) es ∧ OnTime form l es (form.clock l now) (form.clock l now)

theorem TimeWaitTakenRecords.toTaken {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (taken : TimeWaitTakenRecords mem laws config key s cs l h now b) :
    TimeWaitTaken mem laws config key s l h now b := by
  obtain ⟨final, es, run, related, _, atTime, onTime⟩ := taken
  exact ⟨final, es, run, related, atTime, onTime⟩

theorem TimeWaitTakenRecords.toArriveOblRecords {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (taken : TimeWaitTakenRecords mem laws config key s cs l h now b) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now b := by
  obtain ⟨final, es, run, related, step, atTime, onTime⟩ := taken
  exact TcpLayerTopRowsInvPlus.arriveOblRecords_of_done run related step atTime onTime

/-- The decoded transport destination passed the native group filter. -/
def DestinationUnicast (b : Bl) : Prop :=
  ∀ proto dg src dst net, b = .Upward (.Transport proto dg) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false

theorem withPrefix_snoc_local (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  have haux : ∀ acc xs, withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
    intro acc xs; induction xs generalizing acc with
    | nil => simp [withPrefixAux]
    | cons u v ihv =>
      simp only [List.cons_append, withPrefixAux, ihv (acc ++ [u]), List.append_assoc,
        List.singleton_append, List.nil_append]
  simpa [withPrefix] using haux [] p

private theorem timesOk_snoc_inv (pre : List Event) (e : Event)
    (hT : TimesOk (pre ++ [e])) :
    TimesOk pre ∧ ∀ ev ∈ pre, ev.time ≤ e.time := by
  induction pre with
  | nil => exact ⟨trivial, fun _ h => by cases h⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, TimesOk] at hT
      exact ⟨trivial, fun ev hev => by simp at hev; subst hev; exact hT.1⟩
    | cons b tl =>
      simp only [List.cons_append, TimesOk] at hT
      obtain ⟨hTr, hle⟩ := ih hT.2
      refine ⟨⟨hT.1, hTr⟩, fun ev hev => ?_⟩
      simp only [List.mem_cons] at hev
      rcases hev with rfl | hr
      · exact Nat.le_trans hT.1 (hle b (List.mem_cons_self ..))
      · exact hle ev (List.mem_cons.mpr hr)

theorem tsState_lastRecord_le_lastSegment (a : Agreed) (p : List Event)
    (hT : TimesOk p) :
    ∀ tc, tsState a p = some tc →
      tc.lastRecordMs ≤ tc.lastSegmentMs ∧ ∃ ev ∈ p, ev.time = tc.lastSegmentMs := by
  induction p using List.reverseRecOn with
  | nil => intro tc h; cases h
  | append_singleton pre e ih =>
    obtain ⟨hTpre, hle⟩ := timesOk_snoc_inv pre e hT
    intro tc htc
    unfold tsState at htc
    rw [withPrefix_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil] at htc
    change tsStep a (tsState a pre) (pre, e) = some tc at htc
    cases e with
    | sent s =>
      dsimp only [tsStep] at htc
      cases hpre : tsState a pre with
      | none => rw [hpre] at htc; cases htc
      | some c0 =>
        rw [hpre] at htc; obtain rfl := Option.some.inj htc
        obtain ⟨hrec, ev0, hev0, hte0⟩ := ih hTpre c0 hpre
        have hle0 : c0.lastSegmentMs ≤ s.t := by rw [← hte0]; exact hle ev0 hev0
        exact ⟨by dsimp only [tsAfterSend]; omega,
          .sent s, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    | received r =>
      dsimp only [tsStep, rxEffect] at htc
      split at htc
      · split at htc
        · unfold tsInitFrom at htc
          cases hv : r.d.tsVal with
          | none => rw [hv] at htc; cases htc
          | some v =>
            rw [hv] at htc; obtain rfl := Option.some.inj htc
            exact ⟨le_refl _, .received r, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
        · cases hpre : tsState a pre with
          | none => rw [hpre] at htc; cases htc
          | some c0 =>
            rw [hpre] at htc; obtain rfl := Option.some.inj htc
            obtain ⟨hrec, ev0, hev0, hte0⟩ := ih hTpre c0 hpre
            have hle0 : c0.lastSegmentMs ≤ r.t := by rw [← hte0]; exact hle ev0 hev0
            exact ⟨by dsimp only; omega,
              .received r, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      · cases hpre : tsState a pre with
        | none =>
          rw [hpre] at htc
          dsimp only at htc
          split at htc
          · unfold tsInitFrom at htc
            cases hv : r.d.tsVal with
            | none => rw [hv] at htc; cases htc
            | some v =>
              rw [hv] at htc; obtain rfl := Option.some.inj htc
              exact ⟨le_refl _, .received r, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
          · cases htc
        | some c0 =>
          rw [hpre] at htc
          obtain ⟨hrec, ev0, hev0, hte0⟩ := ih hTpre c0 hpre
          have hle0 : c0.lastSegmentMs ≤ r.t := by rw [← hte0]; exact hle ev0 hev0
          dsimp only at htc
          split at htc
          · obtain rfl := Option.some.inj htc
            refine ⟨?_, .received r, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
            dsimp only; split_ifs <;> omega
          · obtain rfl := Option.some.inj htc
            exact ⟨by dsimp only; omega,
              .received r, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    | closed _ _ | closeRequested _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
    | pathProbeRequested _ _ _ =>
      dsimp only [tsStep] at htc
      obtain ⟨hrec, ev0, hev0, hte0⟩ := ih hTpre tc htc
      exact ⟨hrec, ev0, List.mem_append_left _ hev0, hte0⟩

/-! ## `checksumOk` and `Received` symmetry under `netSwap` -/

private theorem onesAdd_lt (a b : Nat) (ha : a < 65536) (hb : b < 65536) :
    onesAdd a b < 65536 := by
  unfold onesAdd; dsimp only; split <;> omega

private theorem onesAdd_right_comm (x a b : Nat) (hx : x < 65536) (ha : a < 65536) (hb : b < 65536) :
    onesAdd (onesAdd x a) b = onesAdd (onesAdd x b) a := by
  unfold onesAdd; dsimp only; split <;> split <;> split <;> split <;> omega

private theorem foldl_onesAdd_lt (ws : List Nat) (hws : ∀ w ∈ ws, w < 65536) :
    ∀ acc < 65536, ws.foldl onesAdd acc < 65536 := by
  induction ws with
  | nil => intro acc hacc; exact hacc
  | cons w rest ih =>
    intro acc hacc
    exact ih (fun u hu => hws u (List.mem_cons_of_mem _ hu))
      (onesAdd acc w) (onesAdd_lt acc w hacc (hws w (List.mem_cons_self ..)))

private theorem foldl_onesAdd_cons_comm (w : Nat) (ws : List Nat) (hw : w < 65536)
    (hws : ∀ u ∈ ws, u < 65536) :
    ∀ acc < 65536, (ws ++ [w]).foldl onesAdd acc = (w :: ws).foldl onesAdd acc := by
  induction ws with
  | nil => intro _ _; rfl
  | cons u rest ih =>
    intro acc hacc
    simp only [List.cons_append, List.foldl_cons]
    have hu : u < 65536 := hws u (List.mem_cons_self ..)
    have hrest : ∀ v ∈ rest, v < 65536 := fun v hv => hws v (List.mem_cons_of_mem _ hv)
    rw [ih hrest (onesAdd acc u) (onesAdd_lt acc u hacc hu)]
    simp only [List.foldl_cons, onesAdd_right_comm acc u w hacc hu hw]

private theorem foldl_onesAdd_append_comm (ws1 ws2 : List Nat)
    (h1 : ∀ w ∈ ws1, w < 65536) (h2 : ∀ w ∈ ws2, w < 65536) :
    ∀ acc < 65536, (ws1 ++ ws2).foldl onesAdd acc = (ws2 ++ ws1).foldl onesAdd acc := by
  induction ws1 generalizing ws2 with
  | nil => intro _ _; simp
  | cons w rest ih =>
    intro acc hacc
    have hw : w < 65536 := h1 w (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, u < 65536 := fun u hu => h1 u (List.mem_cons_of_mem _ hu)
    simp only [List.cons_append, List.foldl_cons]
    rw [ih ws2 hrest h2 (onesAdd acc w) (onesAdd_lt acc w hacc hw)]
    have h12 : ws2 ++ (w :: rest) = (ws2 ++ [w]) ++ rest := by simp [List.append_assoc]
    have hfa := @List.foldl_append _ _ onesAdd acc (ws2 ++ [w]) rest
    rw [h12, hfa]
    have hc := foldl_onesAdd_cons_comm w ws2 hw h2 acc hacc
    simp only [List.foldl_cons] at hc
    rw [hc]
    exact List.foldl_append

private theorem words16_lt (bs : Bytes) : ∀ w ∈ words16 bs, w < 65536 := by
  match bs with
  | [] => intro w hw; cases hw
  | [a] =>
    intro w hw; simp [words16] at hw; subst hw
    have := a.toNat_lt; omega
  | a :: b :: rest =>
    intro w hw; simp [words16] at hw
    rcases hw with rfl | hr
    · have := a.toNat_lt; have := b.toNat_lt; omega
    · exact words16_lt rest w hr

private theorem words16_append_even (xs ys : Bytes) (heven : xs.length % 2 = 0) :
    words16 (xs ++ ys) = words16 xs ++ words16 ys := by
  match xs with
  | [] => rfl
  | [a] => simp at heven
  | a :: b :: rest =>
    simp only [List.cons_append, words16]
    have hrest : rest.length % 2 = 0 := by simp at heven; omega
    rw [words16_append_even rest ys hrest]

private theorem beBytes_length (k n : Nat) : (beBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [beBytes, ih]

theorem checksumOk_netSwap (net : TcpProtoSpec.Network) (bs : Bytes) :
    checksumOk (netSwap net) bs = checksumOk net bs := by
  unfold checksumOk computedChecksum onesSum
  congr 2
  cases net with
  | ipv4 s d =>
    simp only [netSwap, pseudoHeader, List.append_assoc]
    have h4s : (beBytes 4 s.toNat).length % 2 = 0 := by rw [beBytes_length]
    have h4d : (beBytes 4 d.toNat).length % 2 = 0 := by rw [beBytes_length]
    rw [words16_append_even _ _ h4d, words16_append_even _ _ h4s,
      words16_append_even _ _ h4s, words16_append_even _ _ h4d]
    rw [← List.append_assoc (words16 (beBytes 4 d.toNat)),
      ← List.append_assoc (words16 (beBytes 4 s.toNat))]
    have hfa1 := @List.foldl_append _ _ onesAdd 0 (words16 (beBytes 4 d.toNat) ++ words16 (beBytes 4 s.toNat))
      (words16 ([0, protocolTcp] ++ (beBytes 2 bs.length ++ zeroChecksumField bs)))
    have hfa2 := @List.foldl_append _ _ onesAdd 0 (words16 (beBytes 4 s.toNat) ++ words16 (beBytes 4 d.toNat))
      (words16 ([0, protocolTcp] ++ (beBytes 2 bs.length ++ zeroChecksumField bs)))
    rw [hfa1, hfa2]
    have hswap := foldl_onesAdd_append_comm
      (words16 (beBytes 4 d.toNat)) (words16 (beBytes 4 s.toNat))
      (words16_lt _) (words16_lt _) 0 (by decide)
    rw [hswap]
  | ipv6 s d =>
    simp only [netSwap, pseudoHeader, List.append_assoc]
    have h16s : (beBytes 16 s.toNat).length % 2 = 0 := by rw [beBytes_length]
    have h16d : (beBytes 16 d.toNat).length % 2 = 0 := by rw [beBytes_length]
    rw [words16_append_even _ _ h16d, words16_append_even _ _ h16s,
      words16_append_even _ _ h16s, words16_append_even _ _ h16d]
    rw [← List.append_assoc (words16 (beBytes 16 d.toNat)),
      ← List.append_assoc (words16 (beBytes 16 s.toNat))]
    have hfa1 := @List.foldl_append _ _ onesAdd 0 (words16 (beBytes 16 d.toNat) ++ words16 (beBytes 16 s.toNat))
      (words16 (beBytes 4 bs.length ++ ([0, 0, 0, protocolTcp] ++ zeroChecksumField bs)))
    have hfa2 := @List.foldl_append _ _ onesAdd 0 (words16 (beBytes 16 s.toNat) ++ words16 (beBytes 16 d.toNat))
      (words16 (beBytes 4 bs.length ++ ([0, 0, 0, protocolTcp] ++ zeroChecksumField bs)))
    rw [hfa1, hfa2]
    have hswap := foldl_onesAdd_append_comm
      (words16 (beBytes 16 d.toNat)) (words16 (beBytes 16 s.toNat))
      (words16_lt _) (words16_lt _) 0 (by decide)
    rw [hswap]

theorem maxSegmentLen_netSwap (net : TcpProtoSpec.Network) :
    maxSegmentLen (netSwap net) = maxSegmentLen net := by
  cases net <;> rfl

theorem received_netSwap {net : TcpProtoSpec.Network} {bs : Bytes} {seg : Segment}
    (h : Received net bs (.accept seg)) :
    Received (netSwap net) bs (.accept seg) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, by rw [maxSegmentLen_netSwap]; exact h2, h3, h4,
    by rw [checksumOk_netSwap]; exact h5, h6, h7, h8⟩

/-! ## `decode_received_ok_spec_facts` and `below_transport_exact` -/

/-- Exact `TcpProtoSpec.Segment` and `TcpSegmentRfc.Rep` facts extracted from
`segment.decode net bytes = ok (.Ok decoded)` and `arrive.seg_of`. -/
theorem decode_ok_spec_facts {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg) :
    ∃ segSpec : TcpProtoSpec.Segment,
      TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) = .ok segSpec ∧
      Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) ∧
      TcpSegmentRfc.hdrOf decoded.fields = segSpec.header ∧
      TcpSegmentRfc.Rep decoded.options segSpec.options ∧
      segSpec.data = tcpOcts (bytes.val.drop (4 * decoded.fields.data_offset.val)) ∧
      seg.flags = decoded.fields.flags ∧
      seg.seq = decoded.fields.sequence ∧
      seg.ack = decoded.fields.acknowledgment ∧
      seg.window = decoded.fields.window ∧
      seg.text.val = segSpec.data.length ∧
      seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)) ∧
      segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val ∧
      segSpec.header.seq = UInt32.ofNat seg.seq.val ∧
      segSpec.header.ack = UInt32.ofNat seg.ack.val ∧
      segSpec.header.window = UInt16.ofNat seg.window.val ∧
      segSpec.header.srcPort = UInt16.ofNat decoded.fields.source_port.val ∧
      segSpec.header.dstPort = UInt16.ofNat decoded.fields.destination_port.val := by
  have hspec := TcpSegmentRfc.decode_spec net bytes
  rw [hdec, Aeneas.Std.WP.spec_ok] at hspec
  cases hd : TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) with
  | error _ => simp [TcpSegmentRfc.DecOut, hd] at hspec
  | ok segSpec =>
    simp only [TcpSegmentRfc.DecOut, hd] at hspec
    obtain ⟨hhdr, hrep, hdata⟩ := hspec
    have htb : TcpSegmentRfc.tb bytes.val = tcpOcts bytes.val := rfl
    rw [htb] at hd
    have hrec0 : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept segSpec) := by
      have hiff := (TcpProtoSpec.Wire.decode_ok_iff _ _ _).mp hd
      obtain ⟨h1, h2, h3, h4, h5, os, hos, hseq⟩ := hiff
      rw [hseq]
      refine ⟨h1, h2, h3, h4, h5, rfl, rfl, ?_⟩
      exact TcpProtoSpec.Wire.tolerated_of_parse _ _ hos
    obtain ⟨_, _, _, h4do, _⟩ := decode_ok_hdr_facts hdec
    obtain ⟨seg0, hseg0, hseq, hack, hfl, hwin, _, _, htxt, hstmp⟩ := seg_of_spec decoded bytes h4do
    rw [hseg] at hseg0
    obtain rfl := Result.ok_injective hseg0
    have hdlen : segSpec.data.length = bytes.val.length - 4 * decoded.fields.data_offset.val := by
      rw [hdata]; simp [TcpSegmentRfc.tb, List.length_drop]
    have hhdr_fields :
        segSpec.header.flags = TcpProtoSpec.Flags.ofNat decoded.fields.flags.val ∧
        segSpec.header.seq = UInt32.ofNat decoded.fields.sequence.val ∧
        segSpec.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val ∧
        segSpec.header.window = UInt16.ofNat decoded.fields.window.val ∧
        segSpec.header.srcPort = UInt16.ofNat decoded.fields.source_port.val ∧
        segSpec.header.dstPort = UInt16.ofNat decoded.fields.destination_port.val := by
      rw [← hhdr]; simp [TcpSegmentRfc.hdrOf]
    have hstmp' : seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)) := by
      rw [hstmp]; cases decoded.options.timestamps <;> rfl
    refine ⟨segSpec, hd, received_netSwap hrec0, hhdr, hrep, hdata,
      hfl, hseq, hack, hwin, by rw [htxt, hdlen], hstmp',
      by rw [hfl]; exact hhdr_fields.1,
      by rw [hseq]; exact hhdr_fields.2.1,
      by rw [hack]; exact hhdr_fields.2.2.1,
      by rw [hwin]; exact hhdr_fields.2.2.2.1,
      hhdr_fields.2.2.2.2.1, hhdr_fields.2.2.2.2.2⟩

/-- The runtime received segment, its option summary and the exact arrival fields. -/
theorem decode_received_ok_spec_facts {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg) :
    ∃ segSpec : TcpProtoSpec.Segment,
      Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) ∧
      TcpSegmentRfc.hdrOf decoded.fields = segSpec.header ∧
      TcpSegmentRfc.Rep decoded.options segSpec.options ∧
      segSpec.data = tcpOcts (bytes.val.drop (4 * decoded.fields.data_offset.val)) ∧
      seg.flags = decoded.fields.flags ∧
      seg.seq = decoded.fields.sequence ∧
      seg.ack = decoded.fields.acknowledgment ∧
      seg.window = decoded.fields.window ∧
      seg.text.val = segSpec.data.length ∧
      seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)) ∧
      segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val ∧
      segSpec.header.seq = UInt32.ofNat seg.seq.val ∧
      segSpec.header.ack = UInt32.ofNat seg.ack.val ∧
      segSpec.header.window = UInt16.ofNat seg.window.val ∧
      segSpec.header.srcPort = UInt16.ofNat decoded.fields.source_port.val ∧
      segSpec.header.dstPort = UInt16.ofNat decoded.fields.destination_port.val := by
  obtain ⟨segSpec, received, header, hrep⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) hdec
  have hrec0 : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept segSpec) := by
    cases net <;> exact received
  have hhdr : TcpSegmentRfc.hdrOf decoded.fields = segSpec.header := header.symm
  have hdata : segSpec.data = tcpOcts (bytes.val.drop (4 * decoded.fields.data_offset.val)) := by
    have offset := congrArg TcpProtoSpec.Header.dataOffset hrec0.2.2.2.2.2.1
    rw [header] at offset
    change decoded.fields.data_offset.val = TcpProtoSpec.byteAt (tcpOcts bytes.val) 12 / 16 at offset
    rw [hrec0.2.2.2.2.2.2.1]
    unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
    rw [← offset]
    simp only [List.map_drop, tcpOcts]
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨seg0, hseg0, hseq, hack, hfl, hwin, _, _, htxt, hstmp⟩ := seg_of_spec decoded bytes h4do
  rw [hseg] at hseg0
  obtain rfl := Result.ok_injective hseg0
  have hdlen : segSpec.data.length = bytes.val.length - 4 * decoded.fields.data_offset.val := by
    rw [hdata]; simp [tcpOcts, List.length_drop]
  have hhdr_fields :
      segSpec.header.flags = TcpProtoSpec.Flags.ofNat decoded.fields.flags.val ∧
      segSpec.header.seq = UInt32.ofNat decoded.fields.sequence.val ∧
      segSpec.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val ∧
      segSpec.header.window = UInt16.ofNat decoded.fields.window.val ∧
      segSpec.header.srcPort = UInt16.ofNat decoded.fields.source_port.val ∧
      segSpec.header.dstPort = UInt16.ofNat decoded.fields.destination_port.val := by
    rw [← hhdr]; simp [TcpSegmentRfc.hdrOf]
  have hstmp' : seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)) := by
    rw [hstmp]; cases decoded.options.timestamps <;> rfl
  exact ⟨segSpec, received_netSwap hrec0, hhdr, hrep, hdata,
    hfl, hseq, hack, hwin, by rw [htxt, hdlen], hstmp',
    by rw [hfl]; exact hhdr_fields.1,
    by rw [hseq]; exact hhdr_fields.2.1,
    by rw [hack]; exact hhdr_fields.2.2.1,
    by rw [hwin]; exact hhdr_fields.2.2.2.1,
    hhdr_fields.2.2.2.2.1, hhdr_fields.2.2.2.2.2⟩

/-- Exact ECN CE bit computed by `ce_of` and `tcpReading.below`. -/
def dgCeBit (dg : fictionet_interface_datagrams.Datagram (Slice U8)) : Bool :=
  if dg.packet.val.length < 2 then false
  else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
    ((((dg.packet.val.getD 0 0#u8).val % 16 * 16 +
      (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3)
  else
    (((dg.packet.val.getD 1 0#u8).val % 4) == 3)

/-- Exact `Arrival` matching both `tcpReading.below` and `TcpLayerHost.syn_ignored_rfc`. -/
def dgArrival (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (seg : TcpProtoSpec.Segment) :
    TcpProtoSpec.Arrival :=
  { segment := seg
    broadcastDestination :=
      dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup
    sourceValid :=
      !dg.source_directed_broadcast &&
      !dg.source_anycast &&
      !(netSwap (TcpSegmentRfc.netOf net)).remoteGroup
    sourceUnspecified := unspecifiedSource (TcpSegmentRfc.netOf net).localAddress
    more := false
    ce := dgCeBit dg
    returnRoute := none }

theorem ce_of_eq_dgCeBit {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net)) :
    ce_of net dg = ok (dgCeBit dg) := by
  obtain ⟨src0, dst0, net0, haddr0, hnet0, hsrc0, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0
  obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  unfold ce_of dgCeBit
  by_cases hlt : Slice.len dg.packet < 2#usize
  · have hltv : dg.packet.val.length < 2 := by
      have : (Slice.len dg.packet).val < 2 := hlt
      rw [Slice.len_val] at this; simpa [Slice.length] using this
    simp only [hlt, hltv, ↓reduceIte]
  · have hge : 2 ≤ dg.packet.val.length := by
      have : ¬ (Slice.len dg.packet).val < 2 := hlt
      rw [Slice.len_val] at this; simpa [Slice.length] using (Nat.le_of_not_lt this)
    have hnot_lt : ¬ dg.packet.val.length < 2 := by omega
    simp only [hlt, hnot_lt, ↓reduceIte]
    have h0_lt : 0 < dg.packet.val.length := by omega
    have h1_lt : 1 < dg.packet.val.length := by omega
    have hg0 : dg.packet.val.getD 0 0#u8 = dg.packet.val[0]'h0_lt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0_lt]
    have hg1 : dg.packet.val.getD 1 0#u8 = dg.packet.val[1]'h1_lt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1_lt]
    have hhd0 : dg.packet.val.headD 0#u8 = dg.packet.val[0]'h0_lt := by
      rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem h0_lt]; rfl
    rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩
    · have hndiv6 : (dg.packet.val.getD 0 0#u8).val / 16 ≠ 6 := by
        rw [hg0, ← hhd0]
        intro hdiv6
        simp only [toAddr, hdiv6, decide_true, ↓reduceIte] at hsrc0
        cases hsrc0
      simp only [hndiv6, ↓reduceIte]
      obtain ⟨tos, htos, htosv⟩ := TcpLayerScoreboard.ok_of_spec
        (Slice.index_usize_spec dg.packet 1#usize (by simpa [Slice.length] using h1_lt))
      simp only [UScalar.ofNatCore_val_eq] at htosv
      rw [htos, bind_ok]; simp only [lift, bind_ok, ok.injEq, hg1, ← htosv]
      have hand : (tos &&& 3#u8).val = tos.val % 4 := by
        rw [UScalar.val_and]; change (tos.val &&& 3) = tos.val % 4
        have : (3 : Nat) = 2 ^ 2 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]
      by_cases h3 : (tos &&& 3#u8) = 3#u8
      · have heq : tos.val % 4 = 3 := by rw [← hand, h3]; rfl
        simp [h3, heq]
      · have hne : tos.val % 4 ≠ 3 := fun heq => h3 (UScalar.eq_of_val_eq (by rw [hand, heq]; rfl))
        have hbf2 : (tos.val % 4 == 3) = false := beq_eq_false_iff_ne.mpr hne
        simp [h3, hbf2]
    · have hdiv6 : (dg.packet.val.getD 0 0#u8).val / 16 = 6 := by
        rw [hg0, ← hhd0]
        by_contra hndiv6
        simp only [toAddr, hndiv6, decide_false, Bool.false_eq_true, ↓reduceIte] at hsrc0
        cases hsrc0
      simp only [hdiv6, ↓reduceIte]
      obtain ⟨i1, hi1, hi1v⟩ := TcpLayerScoreboard.ok_of_spec
        (Slice.index_usize_spec dg.packet 0#usize (by simpa [Slice.length] using h0_lt))
      obtain ⟨i3, hi3, hi3v, _⟩ := TcpLayerScoreboard.ok_of_spec
        (U8.ShiftLeft_IScalar_spec (i1 &&& 15#u8) 4#i32 (by decide) (by decide))
      obtain ⟨i4, hi4, hi4v⟩ := TcpLayerScoreboard.ok_of_spec
        (Slice.index_usize_spec dg.packet 1#usize (by simpa [Slice.length] using h1_lt))
      obtain ⟨i5, hi5, hi5v, _⟩ := TcpLayerScoreboard.ok_of_spec
        (UScalar.ShiftRight_IScalar_spec i4 4#i32 (by decide) (by decide))
      simp only [UScalar.ofNatCore_val_eq] at hi1v hi4v
      rw [hi1, bind_ok]; simp only [lift, bind_ok]
      rw [hi3, bind_ok, hi4, bind_ok, hi5, bind_ok, ok.injEq, hg0, hg1, ← hi1v, ← hi4v]
      have h15 : (i1 &&& 15#u8).val = i1.val % 16 := by
        rw [UScalar.val_and]; change (i1.val &&& 15) = i1.val % 16
        have : (15 : Nat) = 2 ^ 4 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]
      have hi3_val : i3.val = i1.val % 16 * 16 := by
        rw [hi3v, h15, Nat.shiftLeft_eq]
        have hmod := Nat.mod_lt i1.val (by decide : 0 < 16)
        have h4 : (4#i32).toNat = 4 := by decide
        have h256 : U8.size = 256 := by rw [U8.size_def, U8.numBits_def]; rfl
        rw [h4, h256, Nat.mod_eq_of_lt (by omega)]
      have hi5_val : i5.val = i4.val / 16 := by
        rw [hi5v, Nat.shiftRight_eq_div_pow]; rfl
      have hor_val : (i3 ||| i5).val = i1.val % 16 * 16 + i4.val / 16 := by
        rw [UScalar.val_or, hi3_val, hi5_val]
        have h5lt : i4.val / 16 < 16 := by have := i4.hBounds; change i4.val < 256 at this; omega
        have hmul : i1.val % 16 * 16 = (i1.val % 16) <<< 4 := by rw [Nat.shiftLeft_eq]
        rw [hmul, Nat.shiftLeft_add_eq_or_of_lt h5lt]
      have hand : ((i3 ||| i5) &&& 3#u8).val = (i1.val % 16 * 16 + i4.val / 16) % 4 := by
        rw [UScalar.val_and, hor_val]
        have : (3 : Nat) = 2 ^ 2 - 1 := rfl
        change ((i1.val % 16 * 16 + i4.val / 16) &&& (2 ^ 2 - 1)) = _
        rw [Nat.and_two_pow_sub_one_eq_mod]
      by_cases heq : ((i3 ||| i5) &&& 3#u8) = 3#u8
      · have hv3 : (i1.val % 16 * 16 + i4.val / 16) % 4 = 3 := by rw [← hand, heq]; rfl
        simp [heq, hv3]
      · have hne3 : (i1.val % 16 * 16 + i4.val / 16) % 4 ≠ 3 := fun h =>
          heq (UScalar.eq_of_val_eq (by rw [hand, h]; rfl))
        have hbf : ((i1.val % 16 * 16 + i4.val / 16) % 4 == 3) = false := beq_eq_false_iff_ne.mpr hne3
        simp [heq, hbf]

/-- Exact `tcpReading.below` equality for an incoming `Transport` datagram,
matching `Rx.input` with `dgArrival` and `{ localAddress := toAddr dst, ipOptions := [] }`. -/
theorem below_transport_exact (h : List LayerEv) (proto : U8)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes) :
    let segIn : TcpProtoSpec.SegmentIn :=
      { bytes := tcpOcts bytes.val
        facts :=
          { segment := ()
            broadcastDestination :=
              dg.directed_broadcast ||
              (match dg.link with | .Unicast => false | _ => true) ||
              (netSwap (TcpSegmentRfc.netOf net)).localGroup
            sourceValid :=
              !dg.source_directed_broadcast &&
              !dg.source_anycast &&
              !(netSwap (TcpSegmentRfc.netOf net)).remoteGroup
            sourceUnspecified := unspecifiedSource (toAddr src)
            more := false
            ce := dgCeBit dg
            returnRoute := none }
        ip := { localAddress := toAddr dst, ipOptions := [] } }
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (toAddr src) (toAddr dst) segIn) := by
  intro segIn
  obtain ⟨src0, dst0, net0, haddr0, hnet0, hsrc0, hdst0, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0
  obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨bytes0, hbytes0, hbytes_val⟩ := dg_datagram_ok dg
  rw [hbytes] at hbytes0
  obtain rfl := Result.ok_injective hbytes0
  unfold tcpReading
  dsimp only [segIn, dgCeBit]
  simp only [← hsrc0, ← hdst0, hbytes_val]
  have hbv32 : ∀ x : U32, BitVec.ofNat 32 x.val = x.bv := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.hBounds)
  have hbv128 : ∀ x : U128, BitVec.ofNat 128 x.val = x.bv := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.hBounds)
  by_cases hc : dg.start.val ≤ dg.end.val ∧ dg.end.val ≤ dg.packet.val.length <;>
    simp only [hc, ↓reduceIte, tcpOcts] <;>
    (rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;>
      (simp [toAddr, netSwap, TcpSegmentRfc.netOf, hbv32, hbv128]; try rfl))

/-- `syn_ignored = ok false` implies `discardsSyn (dgArrival dg net segSpec) = false`
and `(segSpec.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false`. -/
theorem syn_ignored_false_facts
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {f : U8} {sy : Syns}
    {segSpec : TcpProtoSpec.Segment}
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored f sy net = ok false)
    (hf : segSpec.header.flags = TcpProtoSpec.Flags.ofNat f.val) :
    discardsSyn (dgArrival dg net segSpec) = false ∧
    (segSpec.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false := by
  obtain ⟨sy0, hsy0, hign0⟩ := TcpLayerHost.syn_ignored_rfc dg net f segSpec hf
  rw [hsy] at hsy0
  obtain rfl := Result.ok_injective hsy0
  rw [hign] at hign0
  have hdis : discardsSyn (dgArrival dg net segSpec) = false := by
    have h1 := Result.ok_injective hign0
    unfold discardsSyn at h1 ⊢
    unfold dgArrival
    cases net <;> exact h1.symm
  refine ⟨hdis, ?_⟩
  unfold discardsSyn dgArrival at hdis
  cases hsyn : segSpec.header.flags.syn
  · rfl
  · simp only [hsyn, Bool.true_and, Bool.or_eq_false_iff] at hdis ⊢
    exact hdis.1.1.2

/-! ## `ends_of` and `network inc.pair` alignment -/

theorem ends_of_eq_row_ends {net : fictionet_proto_tcp.segment.Network}
    {srcPort dstPort : U16} {ends : conn.Ends}
    (hnet : NetMatches net ends.network)
    (hs : srcPort = ends.remote_port) (hd : dstPort = ends.local_port) :
    ends_of net srcPort dstPort = ok ends := by
  subst hs; subst hd
  cases ends with
  | mk en lp rp =>
    dsimp only at hnet ⊢
    cases net with
    | V4 s d =>
      cases en with
      | V4 l r => unfold NetMatches at hnet; obtain ⟨rfl, rfl⟩ := hnet; rfl
      | V6 _ _ => exact False.elim hnet
    | V6 s d =>
      cases en with
      | V6 l r => unfold NetMatches at hnet; obtain ⟨rfl, rfl⟩ := hnet; rfl
      | V4 _ _ => exact False.elim hnet

theorem pair_addrs_and_network_of_match
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {ends : conn.Ends}
    (haddr : (∃ a b, src = .V4 a ∧ dst = .V4 b ∧
        net = .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes b)) ∨
        (∃ a b, src = .V6 a ∧ dst = .V6 b ∧
        net = .V6 (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes b)))
    (hmatch : NetMatches net ends.network) :
    (endsToPair ends).remoteSocket.address = toAddr src ∧
    (endsToPair ends).localSocket.address = toAddr dst ∧
    network (endsToPair ends) = some (netSwap (TcpSegmentRfc.netOf net)) := by
  rcases haddr with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩
  · cases hne : ends.network with
    | V4 l r =>
      rw [hne] at hmatch; unfold NetMatches at hmatch; obtain ⟨rfl, rfl⟩ := hmatch
      refine ⟨?_, ?_, ?_⟩
      · simp [endsToPair, hne, toAddr, u32_from_be_bv_eq]
      · simp [endsToPair, hne, toAddr, u32_from_be_bv_eq]
      · simp [endsToPair, hne, network, netSwap, TcpSegmentRfc.netOf]
    | V6 _ _ => rw [hne] at hmatch; exact False.elim hmatch
  · cases hne : ends.network with
    | V6 l r =>
      rw [hne] at hmatch; unfold NetMatches at hmatch; obtain ⟨rfl, rfl⟩ := hmatch
      refine ⟨?_, ?_, ?_⟩
      · simp [endsToPair, hne, toAddr, u128_from_be_bv_eq]
      · simp [endsToPair, hne, toAddr, u128_from_be_bv_eq]
      · simp [endsToPair, hne, network, netSwap, TcpSegmentRfc.netOf]
    | V4 _ _ => rw [hne] at hmatch; exact False.elim hmatch
where
  u32_from_be_bv_eq (a : Std.Array U8 4#usize) :
      (core.num.U32.from_be_bytes a).bv =
        BitVec.ofNat 32 (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (core.num.U32.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
    have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 32 := by
      have hlen : 8 * (a.val.map UScalar.bv).length = 32 := by simp [a.property]
      exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  u128_from_be_bv_eq (a : Std.Array U8 16#usize) :
      (core.num.U128.from_be_bytes a).bv =
        BitVec.ofNat 128 (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (core.num.U128.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
    have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 128 := by
      have hlen : 8 * (a.val.map UScalar.bv).length = 128 := by simp [a.property]
      exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-! ## `timeWait_send_clean`: on any `TimeWait` row under `TcpTopRel`, `send.una = send.max` -/

private theorem prefixes_take_snoc {α : Type} (tr : List α) (k : Nat) (e : α)
    (hk : tr[k]? = some e) : (tr.take k, e) ∈ prefixes tr := by
  suffices ∀ acc xs j, xs[j]? = some e → (acc ++ xs.take j, e) ∈ prefixesAux acc xs from
    this [] tr k hk
  intro acc xs
  induction xs generalizing acc with
  | nil => intro _ h; cases h
  | cons u v ih =>
    intro j hj
    cases j with
    | zero => simp at hj; subst hj; simp [prefixesAux]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hj
      simp only [prefixesAux, List.mem_cons, List.take_succ_cons]
      right; simpa [List.append_assoc] using ih (acc ++ [u]) j' hj

private theorem withPrefix_snoc (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  suffices ∀ acc xs, withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] from
    by simpa [withPrefix] using this [] p
  intro acc xs
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons u v ih => simp only [List.cons_append, withPrefixAux]; rw [ih (acc ++ [u])]; simp [List.append_assoc]

private theorem prefixes_append_sub {α : Type} (xs ys : List α) :
    ∃ suf, prefixes (xs ++ ys) = prefixes xs ++ suf := by
  suffices ∀ acc xs, ∃ suf, prefixesAux acc (xs ++ ys) = prefixesAux acc xs ++ suf from
    this [] xs
  intro acc xs
  induction xs generalizing acc with
  | nil => exact ⟨prefixesAux acc ys, by simp [prefixesAux]⟩
  | cons u v ih =>
    obtain ⟨suf, hsuf⟩ := ih (acc ++ [u])
    exact ⟨suf, by simp [prefixesAux, hsuf]⟩

private theorem sentNew_mono {M : Type} (a : Agreed) (xs ys : List (Entry M)) :
    sentNew a xs ≤ sentNew a (xs ++ ys) := by
  obtain ⟨suf, hsuf⟩ := prefixes_append_sub xs ys
  unfold sentNew
  rw [hsuf, List.map_append, List.sum_append]
  omega

private theorem written_append {M : Type} (xs ys : List (Entry M)) :
    written (xs ++ ys) = written xs + written ys := by
  unfold written sendStream
  rw [List.filterMap_append, List.flatten_append, List.length_append]

private theorem written_eq_of_no_send {M : Type} (tr : List (Entry M)) (k : Nat)
    (hns : ∀ j, k ≤ j → ∀ t d u p, tr[j]? ≠ some (.user t (.send d u p))) :
    written tr = written (tr.take k) := by
  conv_lhs => rw [← List.take_append_drop k tr]
  rw [written_append]
  suffices written (tr.drop k) = 0 by omega
  unfold written sendStream
  have hfm : (tr.drop k).filterMap (fun e => match e with | .user _ (.send d _ _) => some d | _ => none) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro d hd
    obtain ⟨e, he, hfm⟩ := List.mem_filterMap.mp hd
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    rw [List.getElem?_drop] at hj
    cases e with
    | user t c =>
      cases c with
      | send d0 u p => exact hns (k + j) (by omega) t d0 u p hj
      | _ => simp at hfm
    | _ => simp at hfm
  change (List.filterMap (fun e => match e with | .user _ (.send d _ _) => some d | _ => none) (tr.drop k)).flatten.length = 0
  rw [hfm]; rfl

/-- Pure `EndpointTraceUntimed` helper: once `ourFinSeq (proj tr) = some fs`,
`written tr ≤ sentNew a tr`. -/
theorem written_le_sentNew_of_endpoint {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry M)} {reopened : Bool}
    (het : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    {fs : UInt32} (hof : ourFinSeq (proj tr) = some fs) :
    written tr ≤ sentNew a tr := by
  have hShape := het.1
  have hSendAfter := het.send_after_close
  have hFinAfter := het.fin_after_close
  unfold ourFinSeq at hof
  obtain ⟨tx, hfind, _⟩ := Option.map_eq_some_iff.mp hof
  have hmem_tx := List.mem_of_find?_eq_some hfind
  have hpr : tx.seg.header.flags.fin = true ∧ tx.seg.header.flags.rst = false := by
    have h0 := List.find?_some hfind
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0; exact h0
  have hfin_t : tx.seg.header.flags.fin = true := hpr.1
  have hrst_f : tx.seg.header.flags.rst = false := hpr.2
  obtain ⟨ev, hev, heq⟩ := List.mem_filterMap.mp hmem_tx
  cases ev with
  | sent tx0 =>
    simp [Event.tx?] at heq; subst heq
    obtain ⟨en, hen, hpr_en⟩ := List.mem_filterMap.mp hev
    cases en with
    | sent tx1 m1 =>
      simp [Entry.event?] at hpr_en; subst hpr_en
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hen
      have hpe := prefixes_take_snoc tr k (.sent tx1 m1) hk
      have ⟨hcl, hsum⟩ := hFinAfter (tr.take k, .sent tx1 m1) hpe hfin_t hrst_f
      dsimp only at hsum
      have hwr : written tr = written (tr.take k) := by
        apply written_eq_of_no_send tr k
        intro j hjk t d u p hj
        have hpe_j := prefixes_take_snoc tr j (.user t (.send d u p)) hj
        have hnc := hSendAfter (tr.take j, .user t (.send d u p)) hpe_j
        have hsub_cl : (tr.take j).any Entry.closeCall = true := by
          obtain ⟨e0, he0_mem, he0_cl⟩ := List.any_eq_true.mp hcl
          obtain ⟨m0, hm0⟩ := List.mem_iff_getElem?.mp he0_mem
          have hm0_lt : m0 < k := by
            have := (List.getElem?_eq_some_iff.mp hm0).1; simp at this; omega
          rw [List.getElem?_take_of_lt hm0_lt] at hm0
          have hm0_j : (tr.take j)[m0]? = some e0 := by
            rw [List.getElem?_take_of_lt (by omega)]; exact hm0
          exact List.any_eq_true.mpr ⟨e0, List.mem_of_getElem? hm0_j, he0_cl⟩
        rw [hsub_cl] at hnc; cases hnc
      have hsn_step : sentNew a (tr.take (k + 1)) = sentNew a (tr.take k) + newOctets a (proj (tr.take k)) tx1.seg := by
        rw [List.take_add_one, hk, Option.toList_some]
        unfold sentNew
        rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]
        simp
      have hmono : sentNew a (tr.take (k + 1)) ≤ sentNew a tr := by
        have := sentNew_mono a (tr.take (k + 1)) (tr.drop (k + 1))
        rwa [List.take_append_drop] at this
      omega
    | wire w =>
      simp [Entry.event?] at hpr_en; subst hpr_en
      exact False.elim (hShape _ hen)
    | user _ uc => cases uc <;> simp [Entry.event?] at hpr_en
    | _ => simp [Entry.event?] at hpr_en
  | _ => simp [Event.tx?] at heq

private theorem withPrefix_take_snoc_ev (p : List Event) (k : Nat) (e : Event)
    (hk : p[k]? = some e) : (p.take k, e) ∈ withPrefix p := by
  suffices ∀ acc xs j, xs[j]? = some e → (acc ++ xs.take j, e) ∈ withPrefixAux acc xs from
    this [] p k hk
  intro acc xs
  induction xs generalizing acc with
  | nil => intro _ h; cases h
  | cons a rest ih =>
    intro j hj
    cases j with
    | zero => simp at hj; subst hj; simp [withPrefixAux]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hj
      simp only [withPrefixAux, List.mem_cons, List.take_succ_cons]
      right; simpa [List.append_assoc] using ih (acc ++ [a]) j' hj

private theorem le32_not_lt32_local {a b : UInt32} (h : le32 a b = true) : lt32 b a = false := by
  rw [← TcpProtoSpec.SerialEquivalence.le32_eq] at h
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.le32 TcpProtoSpec.Before.lt32 at h
  unfold TcpProtoSpec.Before.lt32
  cases heq : (a == b) with
  | true =>
    have hab : a = b := beq_iff_eq.mp heq
    subst hab; simp [UInt32.sub_self]
  | false =>
    simp only [heq, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    have hne : a ≠ b := beq_eq_false_iff_ne.mp heq
    have hadd : (b - a) + (a - b) = 0 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp only [UInt32.toBitVec_add, UInt32.toBitVec_sub, BitVec.toNat_add, BitVec.toNat_sub]
      have h0 : (0 : UInt32).toBitVec.toNat = 0 := by decide
      rw [h0]
      have := a.toBitVec.isLt; have := b.toBitVec.isLt; omega
    have htn := congrArg UInt32.toNat hadd
    rw [UInt32.toNat_add] at htn
    change ((b - a).toNat + (a - b).toNat) % 2 ^ 32 = 0 at htn
    have h1 := (b - a).toBitVec.isLt
    have h2 := (a - b).toBitVec.isLt
    have hgt : ¬ (a - b).toNat < 2 ^ 31 := by omega
    simp only [hgt, decide_false, Bool.and_false]

theorem ourFinAcked_implies_ourSyns_ne_nil {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {p : List Event}
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hofa : ourFinAcked a p = true) :
    ourSyns p ≠ [] := by
  intro hnil
  unfold ourFinAcked at hofa
  cases hof : ourFinSeq p with
  | none => rw [hof] at hofa; cases hofa
  | some fs =>
    rw [hof] at hofa; dsimp only at hofa
    have hsnd0 : sndState a p = SndState.init := sndState_init_of_ourSyns_nil a p hnil
    rw [hsnd0] at hofa
    -- Find the FIRST FIN event in `p`
    have hEx : ∃ k, k < p.length ∧ ∃ tx, p[k]? = some (.sent tx) ∧
        tx.seg.header.flags.fin = true ∧ tx.seg.header.flags.rst = false ∧
        finSeqOf tx.seg = fs ∧ ourFinSeq (p.take k) = none := by
      unfold ourFinSeq at hof
      obtain ⟨tx, hfind, hfs⟩ := Option.map_eq_some_iff.mp hof
      have hmem_tx := List.mem_of_find?_eq_some hfind
      have hpr : tx.seg.header.flags.fin = true ∧ tx.seg.header.flags.rst = false := by
        have h0 := List.find?_some hfind
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0; exact h0
      obtain ⟨ev, hev, heq⟩ := List.mem_filterMap.mp hmem_tx
      cases ev with
      | sent tx0 =>
        simp [Event.tx?] at heq; subst heq
        -- Take the least index `k` with a non-RST FIN
        have hex0 : ∃ (k : Nat), ∃ (tx1 : Tx), p[k]? = some (Event.sent tx1) ∧
            tx1.seg.header.flags.fin = true ∧ tx1.seg.header.flags.rst = false := by
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hev
          exact ⟨k, tx0, hk, hpr.1, hpr.2⟩
        classical
        let k := Nat.find hex0
        obtain ⟨tx1, hk1, hf1, hr1⟩ := Nat.find_spec hex0
        have hk_lt : k < p.length := (List.getElem?_eq_some_iff.mp hk1).1
        have hnone : ourFinSeq (p.take k) = none := by
          unfold ourFinSeq
          rw [Option.map_eq_none_iff, List.find?_eq_none]
          intro tx2 htx2
          obtain ⟨ev2, hev2, heq2⟩ := List.mem_filterMap.mp htx2
          cases ev2 with
          | sent tx3 =>
            simp [Event.tx?] at heq2; subst heq2
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hev2
            have hj_lt : j < k := by
              have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
            rw [List.getElem?_take_of_lt hj_lt] at hj
            cases hf3 : tx3.seg.header.flags.fin
            · simp [hf3]
            · cases hr3 : tx3.seg.header.flags.rst
              · exact False.elim (Nat.find_min hex0 hj_lt ⟨tx3, hj, hf3, hr3⟩)
              · simp [hr3]
          | _ => simp [Event.tx?] at heq2
        have hfs1 : finSeqOf tx1.seg = fs := by
          -- `ourFinSeq p = finSeqOf tx1.seg` since `k` is the first FIN in `p`!
          have hsp : p = p.take k ++ [.sent tx1] ++ p.drop (k + 1) := by
            have := (List.take_append_drop k p).symm
            have hdrop : p.drop k = .sent tx1 :: p.drop (k + 1) := by
              have hget : p[k]'hk_lt = .sent tx1 := Option.some.inj ((List.getElem?_eq_getElem hk_lt).symm.trans hk1)
              rw [← hget]; exact List.drop_eq_getElem_cons hk_lt
            rw [hdrop] at this; simpa [List.append_assoc] using this
          have htx_sp : txs p = txs (p.take k) ++ [tx1] ++ txs (p.drop (k + 1)) := by
            conv_lhs => rw [hsp]
            simp [txs, List.filterMap_append, Event.tx?]
          unfold ourFinSeq at hnone
          rw [Option.map_eq_none_iff] at hnone
          have hof' : ourFinSeq p = some (finSeqOf tx1.seg) := by
            unfold ourFinSeq
            rw [htx_sp, List.find?_append, List.find?_append, hnone]
            simp [hf1, hr1]
          unfold ourFinSeq at hof'
          rw [hof'] at hof; exact Option.some.inj hof
        exact ⟨k, hk_lt, tx1, hk1, hf1, hr1, hfs1, hnone⟩
      | _ => simp [Event.tx?] at heq
    obtain ⟨k, _, tx1, hk1, hf1, hr1, hfs1, hnone⟩ := hEx
    have hevOk := hvu.2.2.2.2.2.2.2.2.2.2 (p.take k, .sent tx1) (withPrefix_take_snoc_ev p k (.sent tx1) hk1)
    have hseqOk := hevOk.2.2.2.2.2.2.2.1.1
    unfold SendSequenceOk at hseqOk
    have hnka : keepAliveForm (sndState a (p.take k)) tx1.seg = false := by
      unfold keepAliveForm; simp [Segment.segLen, hf1]
    rw [hnka] at hseqOk; simp only [Bool.false_eq_true, ↓reduceIte] at hseqOk
    have hle := (hseqOk hr1).2.2 hf1
    rw [hnone, hfs1] at hle
    have hnil_k : ourSyns (p.take k) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro s hs
      have : s ∈ ourSyns p := by
        have hsp := (List.take_append_drop k p).symm
        rw [hsp]
        unfold ourSyns txs
        rw [List.filterMap_append, List.map_append, List.filter_append]
        exact List.mem_append_left _ hs
      rw [hnil] at this; cases this
    rw [sndState_init_of_ourSyns_nil a (p.take k) hnil_k] at hle
    have hltf := le32_not_lt32_local hle
    change lt32 fs 0 = false at hltf
    change lt32 fs 0 = true at hofa
    rw [hofa] at hltf; cases hltf

private theorem sndState_snoc_eq (a : Agreed) (p : List Event) (e : Event) :
    sndState a (p ++ [e]) = sndStep a (sndState a p) (p, e) := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem sndState_iss_snoc_of_some (a : Agreed) (p : List Event) (e : Event) {i : UInt32}
    (h : (sndState a p).iss = some i) :
    (sndState a (p ++ [e])).iss = some i := by
  rw [sndState_snoc_eq]
  unfold sndStep
  cases e with
  | sent t =>
    dsimp only
    by_cases h1 : (t.seg.header.flags.rst || keepAliveForm (sndState a p) t.seg) = true
    · simp [h1, h]
    · simp [h1, h]
  | received r =>
    dsimp only
    split <;> (try split) <;> exact h
  | _ => exact h

private theorem sentBefore_snoc_sent_skip (a : Agreed) (p : List Event) (tx : Tx)
    (hskip : (tx.seg.header.flags.rst || keepAliveForm (sndState a p) tx.seg) = true) (y : UInt32) :
    sentBefore a (p ++ [.sent tx]) y = sentBefore a p y := by
  unfold sentBefore sentOctets
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only; rw [hskip]; rfl

private theorem sentBefore_snoc_sent_nil (a : Agreed) (p : List Event) (tx : Tx)
    (hdn : tx.seg.data = []) (y : UInt32) :
    sentBefore a (p ++ [.sent tx]) y = sentBefore a p y := by
  unfold sentBefore sentOctets
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  by_cases hskip : (tx.seg.header.flags.rst || keepAliveForm (sndState a p) tx.seg) = true
  · simp [hskip]
  · simp [hskip, hdn]

private theorem sentBefore_snoc_received_false (a : Agreed) (p : List Event) (r : Rx)
    (hfalse : ∀ z, sentBefore a p z = false) (y : UInt32) :
    sentBefore a (p ++ [.received r]) y = false := by
  have hnil : sentOctets a p = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro h hh
    have h0 := hfalse h.seq
    unfold sentBefore at h0
    have htrue : (sentOctets a p).any (fun x => x.seq == h.seq) = true :=
      List.any_eq_true.mpr ⟨h, hh, beq_self_eq_true h.seq⟩
    rw [htrue] at h0; cases h0
  unfold sentBefore sentOctets at hnil ⊢
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hnil]
  dsimp only
  split <;> rfl

private theorem sentBefore_snoc_other (a : Agreed) (p : List Event) (e : Event)
    (hns : ∀ t, e ≠ .sent t) (hnr : ∀ r, e ≠ .received r) (y : UInt32) :
    sentBefore a (p ++ [e]) y = sentBefore a p y := by
  unfold sentBefore sentOctets
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | sent t => exact False.elim (hns t rfl)
  | received r => exact False.elim (hnr r rfl)
  | _ => rfl

private theorem removeAnsweredRst_subset (s : Segment) :
    ∀ o o', TcpProtoSpec.removeAnsweredRst s o = some o' → ∀ q ∈ o', q ∈ o := by
  intro o
  induction o with
  | nil => intro _ h; cases h
  | cons r rest ih =>
    intro o' h q hq
    cases r with
    | rst orig =>
      unfold TcpProtoSpec.removeAnsweredRst at h
      split at h
      · cases h; exact List.mem_cons_of_mem _ hq
      · cases hm : TcpProtoSpec.removeAnsweredRst s rest with
        | none => rw [hm] at h; cases h
        | some rest' =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h
          subst h
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih rest' hm q hq')
    | ack _ | ackData | synAck =>
      unfold TcpProtoSpec.removeAnsweredRst at h
      cases hm : TcpProtoSpec.removeAnsweredRst s rest with
      | none => rw [hm] at h; cases h
      | some rest' =>
        rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih rest' hm q hq')

private theorem removeAnsweredRst_isSome_of_any (s : Segment) :
    ∀ l, l.any (fun q => match q with | .rst orig => decide (RstFormOk orig s) | _ => false) = true →
      ∃ l', TcpProtoSpec.removeAnsweredRst s l = some l' := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons r rest ih =>
    intro h
    cases r with
    | rst orig =>
      unfold TcpProtoSpec.removeAnsweredRst
      by_cases hrf : RstFormOk orig s
      · simp [hrf]
      · simp only [hrf, ↓reduceIte]
        simp only [List.any_cons, decide_eq_false hrf, Bool.false_or] at h
        obtain ⟨l', hl'⟩ := ih h
        exact ⟨.rst orig :: l', by rw [hl']; rfl⟩
    | ack _ | ackData | synAck =>
      simp only [List.any_cons, Bool.false_or] at h
      obtain ⟨l', hl'⟩ := ih h
      exact ⟨_, by unfold TcpProtoSpec.removeAnsweredRst; rw [hl']; rfl⟩

private theorem removeAnsweredRst_rsts_synAck (s : Segment) :
    ∀ rsts rest,
      (∀ q ∈ rsts, ∃ o, q = .rst o) →
      (rsts ++ .synAck :: rest).any
        (fun q => match q with | .rst orig => decide (RstFormOk orig s) | _ => false) = true →
      ∃ rsts' rest',
        TcpProtoSpec.removeAnsweredRst s (rsts ++ .synAck :: rest) = some (rsts' ++ .synAck :: rest') ∧
        (∀ q ∈ rsts', ∃ o, q = .rst o) := by
  intro rsts
  induction rsts with
  | nil =>
    intro rest _ hany
    simp only [List.nil_append, List.any_cons, Bool.false_or] at hany ⊢
    obtain ⟨rest', hrest'⟩ := removeAnsweredRst_isSome_of_any s rest hany
    exact ⟨[], rest', by unfold TcpProtoSpec.removeAnsweredRst; rw [hrest']; rfl, fun _ h => by cases h⟩
  | cons r rsts ih =>
    intro rest hrsts hany
    obtain ⟨orig, rfl⟩ := hrsts r List.mem_cons_self
    have hrsts' : ∀ q ∈ rsts, ∃ o, q = .rst o := fun q hq => hrsts q (List.mem_cons_of_mem _ hq)
    simp only [List.cons_append] at hany ⊢
    unfold TcpProtoSpec.removeAnsweredRst
    by_cases hrf : RstFormOk orig s
    · simp only [hrf, ↓reduceIte]
      exact ⟨rsts, rest, rfl, hrsts'⟩
    · simp only [hrf, ↓reduceIte]
      simp only [List.any_cons, decide_eq_false hrf, Bool.false_or] at hany
      obtain ⟨rsts1, rest1, hrm1, hrsts1⟩ := ih rest hrsts' hany
      refine ⟨.rst orig :: rsts1, rest1, by rw [hrm1]; rfl, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨orig, rfl⟩
      · exact hrsts1 q hq'

private theorem owedStep_sent_all_rst {a : Agreed} {p : List Event} {tx : Tx} {o : List Reply}
    (hall : ∀ q ∈ o, ∃ orig, q = .rst orig) :
    ∀ q ∈ TcpProtoSpec.owedStep a o (p, .sent tx), ∃ orig, q = .rst orig := by
  unfold TcpProtoSpec.owedStep
  dsimp only
  have htail : ∀ q ∈ (match o with
      | [] => []
      | r :: rest => if r.isAck then rest.filter (fun (x : Reply) => !x.isAck) else rest), ∃ orig, q = .rst orig := by
    cases o with
    | nil => intro q hq; cases hq
    | cons r rest =>
      intro q hq
      dsimp only at hq
      have hq_rest : q ∈ rest := by
        split at hq
        · exact (List.mem_filter.mp hq).1
        · exact hq
      exact hall q (List.mem_cons_of_mem _ hq_rest)
  split
  · cases hrm : TcpProtoSpec.removeAnsweredRst tx.seg o with
    | some o' => exact fun q hq => hall q (removeAnsweredRst_subset tx.seg o o' hrm q hq)
    | none => exact htail
  · cases o with
    | nil => intro q hq; cases hq
    | cons r rest =>
      intro q hq
      exact hall q (List.mem_cons_of_mem _ (List.mem_of_mem_filter hq))

private theorem owedReplies_head_synAck_of_iss_none {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {p : List Event}
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hne : ended p = false) :
    ∀ n < p.length,
      (sndState a (p.take n)).iss = none →
      ((peerSyn (p.take n)).isNone = true ∧
        ∀ q ∈ owedReplies a (p.take n), ∃ o, q = .rst o) ∨
      ((peerSyn (p.take n)).isSome = true ∧
        ∃ rsts rest, owedReplies a (p.take n) = rsts ++ .synAck :: rest ∧
          ∀ q ∈ rsts, ∃ o, q = .rst o) := by
  have hEvs := hvu.2.2.2.2.2.2.2.2.2.2
  intro n
  induction n with
  | zero =>
    intro _ _
    exact Or.inl ⟨by simp [peerSyn, rxs], fun _ h => by simp [owedReplies, withPrefix, withPrefixAux] at h⟩
  | succ n ih =>
    intro hnlt hiss_succ
    have hlt_n : n < p.length := by omega
    obtain ⟨en, hen⟩ : ∃ en, p[n]? = some en := ⟨p[n]'hlt_n, List.getElem?_eq_getElem hlt_n⟩
    have htk : p.take (n + 1) = p.take n ++ [en] := by rw [List.take_add_one, hen, Option.toList_some]
    -- `iss = none` at `n + 1` implies `iss = none` at `n`
    have hiss_n : (sndState a (p.take n)).iss = none := by
      rw [htk] at hiss_succ
      cases h0 : (sndState a (p.take n)).iss with
      | none => rfl
      | some i0 =>
        have h1 := sndState_iss_snoc_of_some a (p.take n) en h0
        rw [h1] at hiss_succ; cases hiss_succ
    have hevOk := hEvs (p.take n, en) (withPrefix_take_snoc_ev p n en hen)
    -- Also `n + 1 < p.length` means there is a next event `e_next` after `p.take (n + 1)`!
    obtain ⟨e_next, hnext⟩ : ∃ e_next, p[n + 1]? = some e_next := ⟨p[n + 1]'hnlt, List.getElem?_eq_getElem hnlt⟩
    have hevNext := hEvs (p.take (n + 1), e_next) (withPrefix_take_snoc_ev p (n + 1) e_next hnext)
    have hne_succ : ended (p.take (n + 1)) = false := hevNext.2.1
    have hno_aw_succ : awaitingRstClose (p.take (n + 1)) = false := by
      cases haw : awaitingRstClose (p.take (n + 1)) with
      | false => rfl
      | true =>
        exfalso
        have h1 := hevNext.2.2.1 haw
        have hend_t : ended p = true := by
          unfold ended
          apply List.any_eq_true.mpr
          refine ⟨(p.take (n + 1), e_next), withPrefix_take_snoc_ev p (n + 1) e_next hnext, ?_⟩
          cases e_next with
          | sent _ => exact haw
          | _ => simp at h1
        rw [hne] at hend_t; cases hend_t
    have hno_pab_succ : pendingAbort a (p.take (n + 1)) = false := by
      cases hpab : pendingAbort a (p.take (n + 1)) with
      | false => rfl
      | true =>
        exfalso
        have h1 := hevNext.2.2.2.1 hpab
        have hend_t : ended p = true := by
          unfold ended
          apply List.any_eq_true.mpr
          refine ⟨(p.take (n + 1), e_next), withPrefix_take_snoc_ev p (n + 1) e_next hnext, ?_⟩
          cases e_next with
          | closed _ _ => rfl
          | _ => simp at h1
        rw [hne] at hend_t; cases hend_t
    have hih := ih hlt_n hiss_n
    rw [htk]
    cases en with
    | received r =>
      have hact_ne_end : r.d.action ≠ .reset ∧ r.d.action ≠ .toListen ∧ r.d.action ≠ .reopen := by
        have h0 : ended (p.take n ++ [.received r]) = false := by rwa [← htk]
        unfold ended at h0
        rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil] at h0
        simp only [Bool.or_eq_false_iff, Bool.or_false, beq_iff_eq] at h0
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp [h] at h0
      have hact_ne_rstc : r.d.action ≠ .rstClose := by
        intro h
        have h0 : awaitingRstClose (p.take n ++ [.received r]) = false := by rwa [← htk]
        unfold awaitingRstClose lastRxTx at h0
        rw [List.filter_append] at h0
        simp [List.getLast?_append_of_ne_nil, h] at h0
      have hnot_clear : (r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen) = false := by
        simp [hact_ne_end.1, hact_ne_end.2.1, hact_ne_end.2.2]
      have hnot_rc_b : (r.d.action == .rstClose) = false := beq_eq_false_iff_ne.mpr hact_ne_rstc
      have hno_syns_n : ourSyns (p.take n) = [] := by
        have hns_aux : ∀ m ≤ n, (sndState a (p.take m)).iss = none → ourSyns (p.take m) = [] := by
          intro m
          induction m with
          | zero => intro _ _; rfl
          | succ m ihm =>
            intro hm hiss_m1
            have hltm : m < p.length := by omega
            obtain ⟨em, hem⟩ : ∃ em, p[m]? = some em := ⟨p[m]'hltm, List.getElem?_eq_getElem hltm⟩
            have htkm : p.take (m + 1) = p.take m ++ [em] := by rw [List.take_add_one, hem, Option.toList_some]
            have hiss_m : (sndState a (p.take m)).iss = none := by
              rw [htkm] at hiss_m1
              cases h0 : (sndState a (p.take m)).iss with
              | none => rfl
              | some _ =>
                have h1 := sndState_iss_snoc_of_some a (p.take m) em h0
                rw [h1] at hiss_m1; cases hiss_m1
            have ihm0 := ihm (by omega) hiss_m
            rw [htkm]
            cases em with
            | sent txm =>
              have htxm_nsyn : txm.seg.isSyn = false := by
                cases hsyn : txm.seg.isSyn with
                | false => rfl
                | true =>
                  exfalso
                  have hevM := hEvs (p.take m, .sent txm) (withPrefix_take_snoc_ev p m (.sent txm) hem)
                  have hrf : txm.seg.header.flags.rst = false := by
                    cases hr : txm.seg.header.flags.rst with
                    | false => rfl
                    | true =>
                      have hrul := hevM.2.2.2.2.2.2.2.1.2.2.1
                      cases howm : owedReplies a (p.take m) with
                      | nil => rw [howm] at hrul; have := (hrul hr).2.2.2; unfold Segment.isSyn at hsyn; rw [this] at hsyn; cases hsyn
                      | cons rm0 _ =>
                        rw [howm] at hrul
                        rcases hrul with hrep | ⟨_, hany⟩ | ⟨_, _, _, _, hnsy⟩
                        · cases rm0 with
                          | ack _ => unfold TcpProtoSpec.ReplyOk at hrep; rw [hr] at hrep; cases hrep.2.2.1
                          | ackData => unfold TcpProtoSpec.ReplyOk at hrep; rw [hr] at hrep; cases hrep.2.2.1
                          | synAck => unfold TcpProtoSpec.ReplyOk at hrep; rw [hr] at hrep; cases hrep.2.2.1
                          | rst o =>
                            unfold TcpProtoSpec.ReplyOk RstFormOk at hrep
                            have hnsy := hrep.2.2.2.2.1; unfold Segment.isSyn at hsyn; rw [hnsy] at hsyn; cases hsyn
                        · obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hany
                          cases q with
                          | rst orig =>
                            have hro : RstFormOk orig txm.seg := of_decide_eq_true hq
                            have hnsy := hro.2.2.2.2.1; unfold Segment.isSyn at hsyn; rw [hnsy] at hsyn; cases hsyn
                          | ack _ | ackData | synAck => cases hq
                        · unfold Segment.isSyn at hsyn; rw [hnsy] at hsyn; cases hsyn
                  have hka : keepAliveForm (sndState a (p.take m)) txm.seg = false := by
                    unfold keepAliveForm; unfold Segment.isSyn at hsyn; simp [hsyn]
                  rw [htkm] at hiss_m1
                  unfold sndState at hiss_m1
                  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hiss_m1
                  have h1 : (withPrefix (p.take m)).foldl (sndStep a) SndState.init = sndState a (p.take m) := rfl
                  rw [h1] at hiss_m1
                  unfold sndStep at hiss_m1
                  simp [hrf, hka, hiss_m, hsyn] at hiss_m1
              unfold ourSyns txs at ihm0 ⊢
              rw [List.filterMap_append, List.map_append, List.filter_append]
              simpa [Event.tx?, htxm_nsyn] using ihm0
            | _ =>
              unfold ourSyns txs at ihm0 ⊢
              rw [List.filterMap_append, List.map_append, List.filter_append]
              simpa [Event.tx?] using ihm0
        exact hns_aux n (le_refl _) hiss_n
      rcases hih with ⟨hps_none, how_rst⟩ | ⟨hps_some, rsts, rest, how_cons, hrsts⟩
      · have hps0 : peerSyn (p.take n) = none := Option.isNone_iff_eq_none.mp hps_none
        have hph_start : phase a (p.take n) = .start := by
          unfold phase established; simp [hps0, hno_syns_n]
        have hrecv := hevOk.2.2.2.2.2.2
        have hps0_f : (rxs (p.take n)).find? (fun x => x.seg.isSyn && x.d.action == .process) = none := hps0
        have hdrop_case : r.d.action = .dropSilent →
            ((peerSyn (p.take n ++ [.received r])).isNone = true ∧
              ∀ q ∈ owedReplies a (p.take n ++ [.received r]), ∃ o, q = .rst o) := by
          intro hact_drop
          refine ⟨?_, ?_⟩
          · unfold peerSyn; rw [show rxs (p.take n ++ [.received r]) = rxs (p.take n) ++ [r] by
              simp [rxs, List.filterMap_append, Event.rx?]]
            rw [List.find?_append, hps0_f]; simp [hact_drop]
          · unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have h1 : (withPrefix (p.take n)).foldl (TcpProtoSpec.owedStep a) [] = owedReplies a (p.take n) := rfl
            rw [h1]; unfold TcpProtoSpec.owedStep demandedReply
            simp only [hact_drop, beq_self_eq_true, reduceCtorEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              settleOwed_of_ourSyns_nil r _ hno_syns_n]
            exact how_rst
        have hreply_case (hreply : r.d.action = .replyRst) :
            ((peerSyn (p.take n ++ [.received r])).isNone = true ∧
              ∀ q ∈ owedReplies a (p.take n ++ [.received r]), ∃ o, q = .rst o) := by
          refine ⟨?_, ?_⟩
          · unfold peerSyn; rw [show rxs (p.take n ++ [.received r]) = rxs (p.take n) ++ [r] by
              simp [rxs, List.filterMap_append, Event.rx?]]
            rw [List.find?_append, hps0_f]; simp [hreply]
          · unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have h1 : (withPrefix (p.take n)).foldl (TcpProtoSpec.owedStep a) [] = owedReplies a (p.take n) := rfl
            rw [h1]; unfold TcpProtoSpec.owedStep demandedReply
            simp only [hreply, reduceCtorEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              settleOwed_of_ourSyns_nil r _ hno_syns_n]
            intro q hq
            rcases List.mem_append.mp hq with hq1 | hq2
            · exact how_rst q hq1
            · simp only [List.mem_singleton] at hq2; exact ⟨r.seg, hq2⟩
        by_cases hdis : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) = true
        · have hact_drop : r.d.action = .dropSilent := by
            have := hrecv.2.2.2.2.2.2.2.1; rw [hdis] at this; exact this
          exact Or.inl (hdrop_case hact_drop)
        · have hdis_f : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) = false := by
            cases h0 : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) <;> simp_all
          have hact := hrecv.2.2.2.2.2.2.2.1
          rw [hdis_f] at hact; simp only [Bool.false_eq_true, ↓reduceIte] at hact
          unfold ActionOk at hact; rw [hph_start] at hact
          simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hact
          cases hack : r.seg.header.flags.ack with
          | true =>
            simp only [hack, ↓reduceIte] at hact
            cases hrst : r.seg.header.flags.rst with
            | true =>
              simp only [hrst, ↓reduceIte] at hact
              exact Or.inl (hdrop_case hact)
            | false =>
              simp only [hrst, Bool.false_eq_true, ↓reduceIte] at hact
              exact Or.inl (hreply_case hact)
          | false =>
            simp only [hack, Bool.false_eq_true, ↓reduceIte] at hact
            cases hrst : r.seg.header.flags.rst with
            | true =>
              simp only [hrst, ↓reduceIte] at hact
              exact Or.inl (hdrop_case hact)
            | false =>
              simp only [hrst, Bool.false_eq_true, ↓reduceIte] at hact
              cases hsyn_r : r.seg.header.flags.syn with
              | true =>
                simp only [hsyn_r, ↓reduceIte] at hact
                rcases hact with hact | ⟨_, hreply⟩
                · right
                  refine ⟨?_, owedReplies a (p.take n), [], ?_, how_rst⟩
                  · unfold peerSyn; rw [show rxs (p.take n ++ [.received r]) = rxs (p.take n) ++ [r] by
                      simp [rxs, List.filterMap_append, Event.rx?]]
                    rw [List.find?_append, hps0_f]; simp [Segment.isSyn, hsyn_r, hact]
                  · unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
                    have h1 : (withPrefix (p.take n)).foldl (TcpProtoSpec.owedStep a) [] = owedReplies a (p.take n) := rfl
                    rw [h1]; unfold TcpProtoSpec.owedStep demandedReply
                    simp [hact, hph_start, settleOwed_of_ourSyns_nil r _ hno_syns_n]
                · exact Or.inl (hreply_case hreply)
              | false =>
                simp only [hsyn_r, Bool.false_eq_true, ↓reduceIte] at hact
                exact Or.inl (hdrop_case hact)
      · right
        have hps_s' : (peerSyn (p.take n ++ [.received r])).isSome = true := by
          obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp hps_some
          unfold peerSyn at hps ⊢
          rw [show rxs (p.take n ++ [.received r]) = rxs (p.take n) ++ [r] by
            simp [rxs, List.filterMap_append, Event.rx?]]
          rw [List.find?_append, hps]; rfl
        refine ⟨hps_s', ?_⟩
        unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have h1 : (withPrefix (p.take n)).foldl (TcpProtoSpec.owedStep a) [] = rsts ++ .synAck :: rest := how_cons
        rw [h1]; unfold TcpProtoSpec.owedStep
        simp only [hnot_clear, Bool.false_eq_true, ↓reduceIte, settleOwed_of_ourSyns_nil r _ hno_syns_n]
        cases demandedReply a (p.take n) r with
        | none => exact ⟨rsts, rest, rfl, hrsts⟩
        | some dr =>
          simp only [hnot_rc_b, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rsts, rest ++ [dr], by simp [List.append_assoc], hrsts⟩
    | sent tx =>
      rcases hih with ⟨hps_none, how_rst⟩ | ⟨hps_some, rsts, rest, how_cons, hrsts⟩
      · left
        have hps' : (peerSyn (p.take n ++ [.sent tx])).isNone = true := by
          unfold peerSyn at hps_none ⊢
          simpa [rxs, List.filterMap_append, Event.rx?] using hps_none
        refine ⟨hps', ?_⟩
        unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have h1 : (withPrefix (p.take n)).foldl (owedStep a) [] = owedReplies a (p.take n) := rfl
        rw [h1]
        exact owedStep_sent_all_rst how_rst
      · have hps_s' : (peerSyn (p.take n ++ [.sent tx])).isSome = true := by
          unfold peerSyn at hps_some ⊢
          simpa [rxs, List.filterMap_append, Event.rx?] using hps_some
        have hrf_or : tx.seg.header.flags.rst = true := by
          have hrul := hevOk.2.2.2.2.2.2.2.1.2.2.1
          rw [how_cons] at hrul
          cases rsts with
          | nil =>
            simp only [List.nil_append] at hrul
            rcases hrul with hrep | ⟨hrst, _⟩ | ⟨hrst, _, _, _, _⟩
            · exfalso
              unfold TcpProtoSpec.ReplyOk at hrep
              have hsyn_t : tx.seg.isSyn = true := hrep.1
              have hrf : tx.seg.header.flags.rst = false := hrep.2.2.1
              have hka : keepAliveForm (sndState a (p.take n)) tx.seg = false := by
                unfold keepAliveForm; simp [hrep.1]
              rw [htk] at hiss_succ
              unfold sndState at hiss_succ
              rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hiss_succ
              have h1 : (withPrefix (p.take n)).foldl (sndStep a) SndState.init = sndState a (p.take n) := rfl
              rw [h1] at hiss_succ; unfold sndStep at hiss_succ
              simp [hrf, hka, hiss_n, hsyn_t] at hiss_succ
            · exact hrst
            · exact hrst
          | cons q0 rsts' =>
            obtain ⟨o0, rfl⟩ := hrsts q0 List.mem_cons_self
            simp only [List.cons_append] at hrul
            rcases hrul with hrep | ⟨hrst, _⟩ | ⟨hrst, _, _, _, _⟩
            · unfold TcpProtoSpec.ReplyOk RstFormOk at hrep; exact hrep.2.2.2.1
            · exact hrst
            · exact hrst
        have hany : (rsts ++ .synAck :: rest).any
            (fun q => match q with | .rst orig => decide (RstFormOk orig tx.seg) | _ => false) = true := by
          by_contra hnf
          have hbf : ((rsts ++ .synAck :: rest).any
              (fun q => match q with | .rst orig => decide (RstFormOk orig tx.seg) | _ => false)) = false := by
            cases h0 : (rsts ++ .synAck :: rest).any
              (fun q => match q with | .rst orig => decide (RstFormOk orig tx.seg) | _ => false) <;> simp_all
          have hpab_t : pendingAbort a (p.take (n + 1)) = true := by
            rw [htk]; unfold pendingAbort
            rw [List.getLast?_concat, List.dropLast_concat]
            dsimp only
            rw [hrf_or, how_cons]
            simp only [Bool.true_and, Bool.not_eq_true']
            exact hbf
          rw [hno_pab_succ] at hpab_t; cases hpab_t
        obtain ⟨rsts', rest', hrm, hrsts'⟩ := removeAnsweredRst_rsts_synAck tx.seg rsts rest hrsts hany
        right
        refine ⟨hps_s', rsts', rest', ?_, hrsts'⟩
        unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have h1 : (withPrefix (p.take n)).foldl (TcpProtoSpec.owedStep a) [] = rsts ++ .synAck :: rest := how_cons
        rw [h1]; unfold TcpProtoSpec.owedStep; simp [hrf_or, hrm]
    | closed t c =>
      exfalso
      have hend_t : ended (p.take (n + 1)) = true := by
        rw [htk]; unfold ended; rw [withPrefix_snoc, List.any_append]; simp
      rw [hne_succ] at hend_t; cases hend_t
    | cwndReduced t =>
      have hps_eq : peerSyn (p.take n ++ [.cwndReduced t]) = peerSyn (p.take n) := by
        unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
      have how_eq : owedReplies a (p.take n ++ [.cwndReduced t]) = owedReplies a (p.take n) := by
        unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      rw [hps_eq, how_eq]; exact hih
    | pathMtuReduced t v =>
      have hps_eq : peerSyn (p.take n ++ [.pathMtuReduced t v]) = peerSyn (p.take n) := by
        unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
      have how_eq : owedReplies a (p.take n ++ [.pathMtuReduced t v]) = owedReplies a (p.take n) := by
        unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      rw [hps_eq, how_eq]; exact hih
    | pathMtuConfirmed t v =>
      have hps_eq : peerSyn (p.take n ++ [.pathMtuConfirmed t v]) = peerSyn (p.take n) := by
        unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
      have how_eq : owedReplies a (p.take n ++ [.pathMtuConfirmed t v]) = owedReplies a (p.take n) := by
        unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      rw [hps_eq, how_eq]; exact hih
    | pathProbeRequested t v u =>
      have hps_eq : peerSyn (p.take n ++ [.pathProbeRequested t v u]) = peerSyn (p.take n) := by
        unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
      have how_eq : owedReplies a (p.take n ++ [.pathProbeRequested t v u]) = owedReplies a (p.take n) := by
        unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      rw [hps_eq, how_eq]; exact hih
    | closeRequested t =>
      have hps_eq : peerSyn (p.take n ++ [.closeRequested t]) = peerSyn (p.take n) := by
        unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
      have how_eq : owedReplies a (p.take n ++ [.closeRequested t]) = owedReplies a (p.take n) := by
        unfold owedReplies; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      rw [hps_eq, how_eq]; exact hih

/-- Pure `EndpointTraceUntimed` helper: when `sendStream tr = []` (`written tr = 0`),
`ended (proj tr) = false`, and `ourFinAcked a (proj tr) = true`, `(sndState a (proj tr)).una ≠ iss0`. -/
private theorem ourFinAcked_una_ne_iss_of_written_zero {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry M)} {reopened : Bool}
    (het : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hne : ended (proj tr) = false)
    (hwr0 : written tr = 0)
    (hofa : ourFinAcked a (proj tr) = true)
    {iss0 : UInt32} (hiss : (sndState a (proj tr)).iss = some iss0) :
    (sndState a (proj tr)).una ≠ iss0 := by
  have hShape := het.1
  have hValid := het.2.2.2.2.1
  have hSendData := het.send_data
  have hEvs := hValid.2.2.2.2.2.2.2.2.2.2
  have hstream_nil : sendStream tr = [] := List.eq_nil_of_length_eq_zero hwr0
  -- Every `streamSend` in `tr` has `newOctets = 0` (so `data = []` on every new send).
  -- More directly: by induction on `n ≤ tr.length`, before our FIN,
  -- `(sndState a (proj (tr.take n))).iss = some i → nxt = i + 1`!
  have hno_new_data : ∀ k x m, tr[k]? = some (.sent x m) →
      streamSend a (proj (tr.take k)) x.seg = true →
      ∀ j < x.seg.data.length, sentBefore a (proj (tr.take k)) (x.seg.firstDataSeq + UInt32.ofNat j) = true := by
    intro k x m hk hss j hj
    cases hsb : sentBefore a (proj (tr.take k)) (x.seg.firstDataSeq + UInt32.ofNat j) with
    | true => rfl
    | false =>
      exfalso
      have hpe := prefixes_take_snoc tr k (.sent x m) hk
      have hsd := hSendData (tr.take k, .sent x m) hpe hss j hj hsb
      have hsub_nil : sendStream (tr.take k) = [] := by
        have hlen : (sendStream (tr.take k)).length ≤ (sendStream tr).length := by
          conv_rhs => rw [← List.take_append_drop k tr]
          unfold sendStream; rw [List.filterMap_append, List.flatten_append, List.length_append]; omega
        rw [hstream_nil] at hlen; exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      rw [hsub_nil] at hsd; simp at hsd
  -- Induct on prefixes of `tr` while `ourFinSeq = none`:
  -- `sndState` has `iss = none → una = 0 ∧ nxt = 0`, `iss = some i → nxt = i + 1`,
  -- and every `sentBefore` byte is `false` (no data bytes ever sent!).
  have hinv_pre : ∀ n ≤ tr.length, ourFinSeq (proj (tr.take n)) = none →
      (∀ i, (sndState a (proj (tr.take n))).iss = some i →
        (sndState a (proj (tr.take n))).nxt = i + 1) ∧
      (∀ y, sentBefore a (proj (tr.take n)) y = false) := by
    intro n
    induction n with
    | zero =>
      intro _ _
      exact ⟨fun _ h => by simp [proj, sndState, withPrefix, withPrefixAux, SndState.init] at h,
        fun _ => by simp [proj, sentBefore, sentOctets, withPrefix, withPrefixAux]⟩
    | succ n ih =>
      intro hn hnof
      have hlt : n < tr.length := by omega
      obtain ⟨e, he⟩ : ∃ e, tr[n]? = some e := ⟨tr[n]'hlt, List.getElem?_eq_getElem hlt⟩
      have htk : tr.take (n + 1) = tr.take n ++ [e] := by
        rw [List.take_add_one, he, Option.toList_some]
      have hproj_tk : proj (tr.take (n + 1)) = proj (tr.take n) ++ (match e.event? with | some ev => [ev] | none => []) := by
        rw [htk]; unfold proj; rw [List.filterMap_append]; cases h0 : e.event? <;> simp [h0]
      have hnof_prev : ourFinSeq (proj (tr.take n)) = none := by
        rw [hproj_tk] at hnof
        unfold ourFinSeq txs at hnof ⊢
        rw [List.filterMap_append, List.find?_append] at hnof
        rw [Option.map_eq_none_iff] at hnof ⊢
        cases h0 : (List.filterMap Event.tx? (proj (tr.take n))).find? _ with
        | none => rfl
        | some _ => simp [h0] at hnof
      obtain ⟨ih_nxt, ih_sb⟩ := ih (by omega) hnof_prev
      cases e with
      | sent tx m =>
        have hproj1 : proj (tr.take (n + 1)) = proj (tr.take n) ++ [.sent tx] := by
          simpa [Entry.event?] using hproj_tk
        have hmem_p : (proj (tr.take n), Event.sent tx) ∈ withPrefix (proj tr) := by
          have hsp : proj tr = proj (tr.take n) ++ [.sent tx] ++ proj (tr.drop (n + 1)) := by
            conv_lhs => rw [← List.take_append_drop n tr]
            have hdrop : tr.drop n = Entry.sent tx m :: tr.drop (n + 1) := by
              have hget : tr[n]'hlt = Entry.sent tx m := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans he)
              rw [← hget]; exact List.drop_eq_getElem_cons hlt
            rw [hdrop]; unfold proj; simp [List.filterMap_append, Entry.event?]
          rw [hsp]
          have hget : (proj (tr.take n) ++ [.sent tx] ++ proj (tr.drop (n + 1)))[(proj (tr.take n)).length]? =
              some (.sent tx) := by simp
          simpa [List.take_append_of_le_length (le_refl _)] using
            withPrefix_take_snoc_ev _ (proj (tr.take n)).length (.sent tx) hget
        have hevOk := hEvs _ hmem_p
        have hseqOk := hevOk.2.2.2.2.2.2.2.1.1
        have hfin_f : tx.seg.header.flags.fin = false ∨ tx.seg.header.flags.rst = true := by
          by_cases hr : tx.seg.header.flags.rst = true
          · exact Or.inr hr
          · left
            have hrf : tx.seg.header.flags.rst = false := by cases h0 : tx.seg.header.flags.rst <;> simp_all
            cases hf : tx.seg.header.flags.fin with
            | false => rfl
            | true =>
              rw [hproj1] at hnof
              unfold ourFinSeq txs at hnof
              rw [List.filterMap_append, List.find?_append] at hnof
              simp [Event.tx?, hf, hrf] at hnof
        -- Show `tx.seg.data = []` whenever `streamSend = true`
        have hdata_nil : streamSend a (proj (tr.take n)) tx.seg = true → tx.seg.data = [] := by
          intro hss
          cases hdl : tx.seg.data with
          | nil => rfl
          | cons b rest =>
            exfalso
            have h0 := hno_new_data n tx m he hss 0 (by rw [hdl]; simp)
            rw [ih_sb] at h0; cases h0
        -- Show `tx` cannot advance `nxt` past `iss + 1` and adds no `sentOctets`
        rw [hproj1]
        have hsb' : ∀ y, sentBefore a (proj (tr.take n) ++ [.sent tx]) y = false := by
          intro y
          by_cases hss : streamSend a (proj (tr.take n)) tx.seg = true
          · rw [sentBefore_snoc_sent_nil a (proj (tr.take n)) tx (hdata_nil hss) y]; exact ih_sb y
          · have hskip : (tx.seg.header.flags.rst || keepAliveForm (sndState a (proj (tr.take n))) tx.seg) = true := by
              unfold streamSend at hss
              cases hr : tx.seg.header.flags.rst <;> cases hk : keepAliveForm (sndState a (proj (tr.take n))) tx.seg <;>
                simp [hr, hk] at hss ⊢
            rw [sentBefore_snoc_sent_skip a (proj (tr.take n)) tx hskip y]; exact ih_sb y
        refine ⟨?_, hsb'⟩
        intro i hi
        rw [sndState_snoc_eq] at hi ⊢
        unfold sndStep at hi ⊢
        dsimp only at hi ⊢
        by_cases hskip : (tx.seg.header.flags.rst || keepAliveForm (sndState a (proj (tr.take n))) tx.seg) = true
        · simp only [hskip, ↓reduceIte] at hi ⊢
          exact ih_nxt i hi
        · have hskip_f : (tx.seg.header.flags.rst || keepAliveForm (sndState a (proj (tr.take n))) tx.seg) = false := by
            cases h0 : (tx.seg.header.flags.rst || keepAliveForm (sndState a (proj (tr.take n))) tx.seg) <;> simp_all
          simp only [hskip_f, Bool.false_eq_true, ↓reduceIte] at hi ⊢
          have hrf : tx.seg.header.flags.rst = false := (Bool.or_eq_false_iff.mp hskip_f).1
          have hkf : keepAliveForm (sndState a (proj (tr.take n))) tx.seg = false := (Bool.or_eq_false_iff.mp hskip_f).2
          have hss : streamSend a (proj (tr.take n)) tx.seg = true := by
            unfold streamSend; simp [hrf, hkf]
          have hdn := hdata_nil hss
          have hff : tx.seg.header.flags.fin = false := by
            rcases hfin_f with hf | hr; exact hf; rw [hr] at hrf; cases hrf
          cases hiss0 : (sndState a (proj (tr.take n))).iss with
          | none =>
            rw [hiss0] at hi
            dsimp only at hi ⊢
            by_cases hsyn : tx.seg.isSyn = true
            · simp only [hsyn, ↓reduceIte] at hi ⊢
              obtain rfl := Option.some.inj hi
              have hlen1 : tx.seg.segLen = 1 := by
                unfold Segment.segLen; simp [hdn, hff]; unfold Segment.isSyn at hsyn; simp [hsyn]
              rw [hlen1]; rfl
            · simp only [hsyn, Bool.false_eq_true, ↓reduceIte] at hi; rw [hiss0] at hi; cases hi
          | some i0 =>
            rw [hiss0] at hi
            dsimp only at hi ⊢
            obtain rfl := Option.some.inj hi
            have hnxt0 := ih_nxt i0 hiss0
            rw [hnxt0]
            by_cases hsyn : tx.seg.header.flags.syn = true
            · have hseq_eq : tx.seg.header.seq = i0 :=
                hevOk.2.2.2.2.2.2.2.1.2.2.2.1 hsyn i0 hiss0
              have hlen1 : tx.seg.segLen = 1 := by
                unfold Segment.segLen; simp [hdn, hff, hsyn]
              rw [hseq_eq, hlen1]
              have hltf : lt32 (i0 + 1) (i0 + UInt32.ofNat 1) = false :=
                le32_not_lt32_local (by unfold le32; simp)
              simp [hltf]
            · have hsynf : tx.seg.header.flags.syn = false := by
                cases h0 : tx.seg.header.flags.syn <;> simp_all
              have hlen0 : tx.seg.segLen = 0 := by
                unfold Segment.segLen; simp [hdn, hff, hsynf]
              have hseq_eq : tx.seg.header.seq = i0 + 1 := by
                have := (hevOk.sent_rules.synchronized_form hsynf hrf).empty_seq hlen0 hkf
                rwa [hnxt0] at this
              rw [hseq_eq, hlen0]
              have hltf : lt32 (i0 + 1) (i0 + 1 + UInt32.ofNat 0) = false :=
                le32_not_lt32_local (by unfold le32; simp)
              simp [hltf]
      | received rx m =>
        have hproj1 : proj (tr.take (n + 1)) = proj (tr.take n) ++ [.received rx] := by
          simpa [Entry.event?] using hproj_tk
        rw [hproj1]
        have hsb' : ∀ y, sentBefore a (proj (tr.take n) ++ [.received rx]) y = false :=
          sentBefore_snoc_received_false a (proj (tr.take n)) rx ih_sb
        refine ⟨?_, hsb'⟩
        intro i hi
        rw [sndState_snoc_eq] at hi ⊢
        unfold sndStep at hi ⊢
        dsimp only at hi ⊢
        split
        · rename_i h1; simp only [h1, ↓reduceIte] at hi; exact ih_nxt i hi
        · rename_i h1; simp only [h1, ↓reduceIte] at hi
          split
          · rename_i h2; simp only [h2, ↓reduceIte] at hi; exact ih_nxt i hi
          · rename_i h2; simp only [h2, ↓reduceIte] at hi; exact ih_nxt i hi
      | wire w =>
        have hw_nsent : ∀ tx, w ≠ .sent tx := fun tx hw => by
          subst hw; exact hShape _ (List.mem_of_getElem? he)
        have hw_nrecv : ∀ rx, w ≠ .received rx := fun rx hw => by
          subst hw; exact hShape _ (List.mem_of_getElem? he)
        have hproj1 : proj (tr.take (n + 1)) = proj (tr.take n) ++ [w] := by
          simpa [Entry.event?] using hproj_tk
        rw [hproj1]
        have hsnd_eq : sndState a (proj (tr.take n) ++ [w]) = sndState a (proj (tr.take n)) := by
          rw [sndState_snoc_eq]
          cases w with
          | sent tx => exact False.elim (hw_nsent tx rfl)
          | received rx => exact False.elim (hw_nrecv rx rfl)
          | _ => rfl
        have hsb' : ∀ y, sentBefore a (proj (tr.take n) ++ [w]) y = false := fun y =>
          (sentBefore_snoc_other a (proj (tr.take n)) w hw_nsent hw_nrecv y).trans (ih_sb y)
        rw [hsnd_eq]; exact ⟨ih_nxt, hsb'⟩
      | user t uc =>
        cases uc with
        | close =>
          have hproj1 : proj (tr.take (n + 1)) = proj (tr.take n) ++ [.closeRequested t] := by
            simpa [Entry.event?] using hproj_tk
          rw [hproj1]
          have hsnd_eq : sndState a (proj (tr.take n) ++ [.closeRequested t]) = sndState a (proj (tr.take n)) := by
            rw [sndState_snoc_eq]; rfl
          have hsb' : ∀ y, sentBefore a (proj (tr.take n) ++ [.closeRequested t]) y = false := fun y =>
            (sentBefore_snoc_other a (proj (tr.take n)) (.closeRequested t) (fun _ h => by cases h) (fun _ h => by cases h) y).trans (ih_sb y)
          rw [hsnd_eq]; exact ⟨ih_nxt, hsb'⟩
        | _ =>
          have hproj1 : proj (tr.take (n + 1)) = proj (tr.take n) := by
            simpa [Entry.event?] using hproj_tk
          rw [hproj1]; exact ⟨ih_nxt, ih_sb⟩
      | _ =>
        have hproj1 : proj (tr.take (n + 1)) = proj (tr.take n) := by
          simpa [Entry.event?] using hproj_tk
        rw [hproj1]; exact ⟨ih_nxt, ih_sb⟩
  -- Now locate the FIRST FIN entry in `tr`!
  intro huna_eq
  unfold ourFinAcked at hofa
  cases hof : ourFinSeq (proj tr) with
  | none => rw [hof] at hofa; cases hofa
  | some fs =>
    rw [hof, huna_eq] at hofa
    have hex0 : ∃ (k : Nat), ∃ (tx : Tx) (m : SendMore), tr[k]? = some (Entry.sent tx m) ∧
        tx.seg.header.flags.fin = true ∧ tx.seg.header.flags.rst = false := by
      unfold ourFinSeq at hof
      obtain ⟨tx, hfind, _⟩ := Option.map_eq_some_iff.mp hof
      have hmem_tx := List.mem_of_find?_eq_some hfind
      have hpr : tx.seg.header.flags.fin = true ∧ tx.seg.header.flags.rst = false := by
        have h0 := List.find?_some hfind
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0; exact h0
      obtain ⟨ev, hev, heq⟩ := List.mem_filterMap.mp hmem_tx
      cases ev with
      | sent tx0 =>
        simp [Event.tx?] at heq; subst heq
        obtain ⟨en, hen, hpr_en⟩ := List.mem_filterMap.mp hev
        cases en with
        | sent tx1 m1 =>
          simp [Entry.event?] at hpr_en; subst hpr_en
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hen
          exact ⟨k, tx1, m1, hk, hpr.1, hpr.2⟩
        | wire w => simp [Entry.event?] at hpr_en; subst hpr_en; exact False.elim (hShape _ hen)
        | user _ uc => cases uc <;> simp [Entry.event?] at hpr_en
        | _ => simp [Entry.event?] at hpr_en
      | _ => simp [Event.tx?] at heq
    classical
    let k := Nat.find hex0
    obtain ⟨tx1, m1, hk1, hf1, hr1⟩ := Nat.find_spec hex0
    have hk_lt : k < tr.length := (List.getElem?_eq_some_iff.mp hk1).1
    have hnone_k : ourFinSeq (proj (tr.take k)) = none := by
      unfold ourFinSeq
      rw [Option.map_eq_none_iff, List.find?_eq_none]
      intro tx2 htx2
      obtain ⟨ev2, hev2, heq2⟩ := List.mem_filterMap.mp htx2
      cases ev2 with
      | sent tx3 =>
        simp [Event.tx?] at heq2; subst heq2
        obtain ⟨en2, hen2, hpr2⟩ := List.mem_filterMap.mp hev2
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hen2
        have hj_lt : j < k := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
        rw [List.getElem?_take_of_lt hj_lt] at hj
        cases en2 with
        | sent tx4 m4 =>
          simp [Entry.event?] at hpr2; subst hpr2
          cases hf4 : tx4.seg.header.flags.fin
          · simp [hf4]
          · cases hr4 : tx4.seg.header.flags.rst
            · exact False.elim (Nat.find_min hex0 hj_lt ⟨tx4, m4, hj, hf4, hr4⟩)
            · simp [hr4]
        | wire w =>
          simp [Entry.event?] at hpr2; subst hpr2
          exact False.elim (hShape _ (List.mem_of_getElem? hj))
        | user _ uc => cases uc <;> simp [Entry.event?] at hpr2
        | _ => simp [Entry.event?] at hpr2
      | _ => simp [Event.tx?] at heq2
    have hfs_eq : finSeqOf tx1.seg = fs := by
      have hsp : proj tr = proj (tr.take k) ++ [.sent tx1] ++ proj (tr.drop (k + 1)) := by
        conv_lhs => rw [← List.take_append_drop k tr]
        have hdrop : tr.drop k = .sent tx1 m1 :: tr.drop (k + 1) := by
          have hget : tr[k]'hk_lt = .sent tx1 m1 := Option.some.inj ((List.getElem?_eq_getElem hk_lt).symm.trans hk1)
          rw [← hget]; exact List.drop_eq_getElem_cons hk_lt
        rw [hdrop]; unfold proj; simp [List.filterMap_append, Entry.event?]
      have htx_sp : txs (proj tr) = txs (proj (tr.take k)) ++ [tx1] ++ txs (proj (tr.drop (k + 1))) := by
        rw [hsp]; simp [txs, List.filterMap_append, Event.tx?]
      unfold ourFinSeq at hnone_k; rw [Option.map_eq_none_iff] at hnone_k
      have hof' : ourFinSeq (proj tr) = some (finSeqOf tx1.seg) := by
        unfold ourFinSeq; rw [htx_sp, List.find?_append, List.find?_append, hnone_k]; simp [hf1, hr1]
      rw [hof'] at hof; exact Option.some.inj hof
    obtain ⟨hnxt_k, hsb_k⟩ := hinv_pre k (by omega) hnone_k
    -- Obtain `SendOk` at `k`
    have hmem_p : (proj (tr.take k), Event.sent tx1) ∈ withPrefix (proj tr) := by
      have hsp : proj tr = proj (tr.take k) ++ [.sent tx1] ++ proj (tr.drop (k + 1)) := by
        conv_lhs => rw [← List.take_append_drop k tr]
        have hdrop : tr.drop k = .sent tx1 m1 :: tr.drop (k + 1) := by
          have hget : tr[k]'hk_lt = .sent tx1 m1 := Option.some.inj ((List.getElem?_eq_getElem hk_lt).symm.trans hk1)
          rw [← hget]; exact List.drop_eq_getElem_cons hk_lt
        rw [hdrop]; unfold proj; simp [List.filterMap_append, Entry.event?]
      rw [hsp]
      have hget : (proj (tr.take k) ++ [.sent tx1] ++ proj (tr.drop (k + 1)))[(proj (tr.take k)).length]? =
          some (.sent tx1) := by simp
      simpa [List.take_append_of_le_length (le_refl _)] using
        withPrefix_take_snoc_ev _ (proj (tr.take k)).length (.sent tx1) hget
    have hevOk := hEvs _ hmem_p
    have hseqOk := hevOk.2.2.2.2.2.2.2.1.1
    have hkf : keepAliveForm (sndState a (proj (tr.take k))) tx1.seg = false := by
      unfold keepAliveForm; simp [Segment.segLen, hf1]
    unfold SendSequenceOk at hseqOk
    rw [hkf] at hseqOk; simp only [Bool.false_eq_true, ↓reduceIte] at hseqOk
    have hsyn_f : tx1.seg.header.flags.syn = false := by
      cases hs : tx1.seg.header.flags.syn
      · rfl
      · have := (hseqOk hr1).1 hs; rw [hf1] at this; cases this
    have hss1 : streamSend a (proj (tr.take k)) tx1.seg = true := by
      unfold streamSend; simp [hr1, hkf]
    have hdata_nil : tx1.seg.data = [] := by
      cases hdl : tx1.seg.data with
      | nil => rfl
      | cons _ _ =>
        exfalso
        have h0 := hno_new_data k tx1 m1 hk1 hss1 0 (by rw [hdl]; simp)
        rw [hsb_k] at h0; cases h0
    have hle_fin : le32 (sndState a (proj (tr.take k))).nxt fs = true := by
      have := (hseqOk hr1).2.2 hf1
      rwa [hnone_k, hfs_eq] at this
    have hfin_seq : fs = tx1.seg.header.seq := by
      rw [← hfs_eq]; unfold finSeqOf Segment.segLen; simp [hdata_nil, hf1, hsyn_f]
    have hle_seq : le32 tx1.seg.header.seq (sndState a (proj (tr.take k))).nxt = true :=
      (hevOk.sent_rules.synchronized_form hsyn_f hr1).seq_le_next
    -- Once `iss` is `some i`, `iss` stays `some i` forever (`sndStep` never changes `some _`).
    have hiss_mono : ∀ (xs ys : List Event) (i : UInt32),
        (sndState a xs).iss = some i → (sndState a (xs ++ ys)).iss = some i := by
      intro xs ys i hi
      induction ys using List.reverseRecOn with
      | nil => simpa using hi
      | append_singleton ys e ih =>
        rw [← List.append_assoc]
        exact sndState_iss_snoc_of_some a (xs ++ ys) e ih
    cases hiss_k : (sndState a (proj (tr.take k))).iss with
    | none =>
      exfalso
      have hsyned := (hevOk.sent_rules.synchronized_form hsyn_f hr1).synchronized
      have hps_some : (peerSyn (proj (tr.take k))).isSome = true := by
        unfold synced phase established at hsyned
        cases h0 : peerSyn (proj (tr.take k)) <;> simp only [h0, Option.isSome] at hsyned ⊢
        cases h1 : (ourSyns (proj (tr.take k))).isEmpty <;> simp [h1] at hsyned
      have hsp_p : proj tr = proj (tr.take k) ++ [.sent tx1] ++ proj (tr.drop (k + 1)) := by
        conv_lhs => rw [← List.take_append_drop k tr]
        have hdrop : tr.drop k = .sent tx1 m1 :: tr.drop (k + 1) := by
          have hget : tr[k]'hk_lt = .sent tx1 m1 := Option.some.inj ((List.getElem?_eq_getElem hk_lt).symm.trans hk1)
          rw [← hget]; exact List.drop_eq_getElem_cons hk_lt
        rw [hdrop]; unfold proj; simp [List.filterMap_append, Entry.event?]
      have hk_p_lt : (proj (tr.take k)).length < (proj tr).length := by rw [hsp_p]; simp
      have htk_p : (proj tr).take (proj (tr.take k)).length = proj (tr.take k) := by
        rw [hsp_p, List.append_assoc, List.take_append_of_le_length (le_refl _)]; simp
      have hdisj := owedReplies_head_synAck_of_iss_none hValid hne (proj (tr.take k)).length hk_p_lt
        (by rw [htk_p]; exact hiss_k)
      rw [htk_p] at hdisj
      rcases hdisj with ⟨hpn, _⟩ | ⟨_, rsts, rest, how_cons, hrsts⟩
      · rw [Option.isNone_iff_eq_none.mp hpn] at hps_some; cases hps_some
      · have hrul := hevOk.2.2.2.2.2.2.2.1.2.2.1
        rw [how_cons] at hrul
        cases rsts with
        | nil =>
          simp only [List.nil_append] at hrul
          rcases hrul with hrep | ⟨hrst, _⟩ | ⟨hrst, _, _, _, _⟩
          · unfold TcpProtoSpec.ReplyOk at hrep; rw [hsyn_f] at hrep; cases hrep.1
          · rw [hr1] at hrst; cases hrst
          · rw [hr1] at hrst; cases hrst
        | cons q0 rsts' =>
          obtain ⟨o0, rfl⟩ := hrsts q0 List.mem_cons_self
          simp only [List.cons_append] at hrul
          rcases hrul with hrep | ⟨hrst, _⟩ | ⟨hrst, _, _, _, _⟩
          · unfold TcpProtoSpec.ReplyOk RstFormOk at hrep; rw [hr1] at hrep; cases hrep.2.2.2.1
          · rw [hr1] at hrst; cases hrst
          · rw [hr1] at hrst; cases hrst
    | some i0 =>
      have hi0_eq : i0 = iss0 := by
        have hsp : proj tr = proj (tr.take k) ++ proj (tr.drop k) := by
          conv_lhs => rw [← List.take_append_drop k tr]
          unfold proj; exact List.filterMap_append
        have h1 := hiss_mono (proj (tr.take k)) (proj (tr.drop k)) i0 hiss_k
        rw [← hsp, hiss] at h1; exact (Option.some.inj h1).symm
      subst hi0_eq
      have hnxt0 := hnxt_k i0 hiss_k
      rw [hnxt0] at hle_fin hle_seq
      have hfs_i1 : fs = i0 + 1 := by
        rw [hfin_seq] at hle_fin ⊢
        by_contra hne
        have hlt1 : lt32 (i0 + 1) tx1.seg.header.seq = true := by
          unfold le32 at hle_fin
          have hbf : ((i0 + 1) == tx1.seg.header.seq) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
          rwa [hbf, Bool.false_or] at hle_fin
        have := le32_not_lt32_local hle_seq
        rw [hlt1] at this; cases this
      rw [hfs_i1] at hofa
      have hlt_f : lt32 (i0 + 1) i0 = false := by
        rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
        unfold TcpProtoSpec.Before.lt32
        have hsub : i0 - (i0 + 1) = (0 - 1 : UInt32) := by
          apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
          have h0 : (0 : UInt32).toBitVec.toNat = 0 := by decide
          have h1 : (1 : UInt32).toBitVec.toNat = 1 := by decide
          rw [h0, h1]
          have := i0.toBitVec.isLt; omega
        rw [hsub]; decide
      dsimp only at hofa
      rw [hlt_f] at hofa; cases hofa

/-- On any `TimeWait` row under `TcpTopRel`, the send side is completely clean
(`send.una = send.max`, `send.next = send.una`, `send.buffer.len = 0`),
`keep_alive_at = FAR`, `timers.idle = user_timeout_at`, `recv.fin = true`, and
`le32 (sndState inc.agreed inc.proto).una (sndState inc.agreed inc.proto).nxt = true`. -/
theorem timeWait_send_facts {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (htw : row.state = .TimeWait) :
    row.send.una = row.send.max ∧
    row.send.next = row.send.una ∧
    row.send_buffer.len = 0#usize ∧
    row.keep_alive_at = seq.FAR ∧
    row.timers.idle = row.user_timeout_at ∧
    row.recv.fin = true ∧
    le32 (sndState inc.agreed inc.proto).una (sndState inc.agreed inc.proto).nxt = true ∧
    row.send.iss.val < row.send.una.val ∧
    ∃ at', row.send.fin = conn.Fin.Sent at' ∧
      ourFinSeq inc.proto = some (UInt32.ofNat at'.val) ∧ at'.val < row.send.una.val := by
  have hslot := hact.1
  have hrmi := hact.2.2.2
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hwf := hRows.slot_wf i row hslot
  have := (hwf.connected h4t).edge_lt_limit
  have := (hwf.connected h4t).irs_le_next
  have := (hwf.connected h4t).irs_min
  have := (hwf.connected h4t).keep_alive_from
  have := (hwf.connected h4t).last_heard
  have := (hwf.connected h4t).max_lt_limit
  have := (hwf.connected h4t).max_window_limit
  have := (hwf.connected h4t).next_le_edge
  have := (hwf.connected h4t).outstanding_since
  have := (hwf.connected h4t).receive_shift_le
  have := (hwf.connected h4t).rto_max
  have := (hwf.connected h4t).rto_min
  have := (hwf.connected h4t).send_shift_le
  have := (hwf.connected h4t).send_window_limit
  have := (hwf.connected h4t).una_since
  have := (hwf.connected h4t).window_fits_shift
  have := (hwf.connected h4t).window_limit
  have hiss_le_una := (hwf.connected h4t).iss_le_una
  have huna_le_nxt := (hwf.connected h4t).una_le_next
  have hnxt_le_max := (hwf.connected h4t).next_le_max
  have hmax_diff := (hwf.connected h4t).send_room
  have hfin_wf := (hwf.connected h4t).fin_sent
  have hstate := hrmi.state_sync h4t
  rw [htw] at hstate
  have hofa : ourFinAcked inc.agreed inc.proto = true := hstate.2.2.2
  have htw_proto : timeWait inc.agreed inc.proto = true := hstate.1
  have hinc_mem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? hact.2.2.1
  obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hvalid0 := het0.2.2.2.2.1
  have hsyns_ne : ourSyns inc.proto ≠ [] := ourFinAcked_implies_ourSyns_ne_nil hvalid0 hofa
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by
    by_contra hge
    have heq : row.send.max.val = row.send.iss.val := by omega
    exact hsyns_ne (hrmi.unsent_syn_no_syns h4t heq).1
  have hsnd := hrmi.snd_sync h4t hiss_lt_max
  have hfin_ne : row.send.fin ≠ conn.Fin.None := hrmi.fin_in_closing (Or.inr (Or.inr (Or.inr (Or.inr htw))))
  obtain ⟨at', hfin_sent⟩ : ∃ at', row.send.fin = conn.Fin.Sent at' := by
    cases hfn : row.send.fin with
    | None => exact absurd hfn hfin_ne
    | Queued =>
      have hof_none := (hrmi.fin_sent_iff h4t).2 (Or.inr hfn)
      unfold ourFinAcked at hofa; rw [hof_none] at hofa; cases hofa
    | Sent at' => exact ⟨at', rfl⟩
  have hof_eq : ourFinSeq inc.proto = some (UInt32.ofNat at'.val) :=
    (hrmi.fin_sent_iff h4t).1 at' hfin_sent
  have hlt_at_una : lt32 (UInt32.ofNat at'.val) (UInt32.ofNat row.send.una.val) = true := by
    unfold ourFinAcked at hofa; rw [hof_eq, hsnd.2.1] at hofa; exact hofa
  have hwr_le := written_le_sentNew_of_endpoint het0 hof_eq
  have hwr_eq := hrmi.written_eq h4t
  have htext_le : textStart row + row.send_buffer.len.val ≤ max row.send.max.val (textStart row) := by omega
  have hat_lt_una : at'.val < row.send.una.val := by
    by_contra hge
    have hle_at : row.send.una.val ≤ at'.val := by omega
    have hat_eq : at'.val = textStart row + row.send_buffer.len.val := (hfin_wf at' hfin_sent).1 hle_at
    have hdiff_lt : at'.val - row.send.una.val < 2 ^ 31 := by
      unfold textStart at htext_le hat_eq; omega
    have hle32 : le32 (UInt32.ofNat row.send.una.val) (UInt32.ofNat at'.val) = true := by
      rw [← TcpProtoSpec.SerialEquivalence.le32_eq]
      unfold TcpProtoSpec.Before.le32 TcpProtoSpec.Before.lt32
      have hsub : (UInt32.ofNat at'.val - UInt32.ofNat row.send.una.val).toNat = at'.val - row.send.una.val := by
        rw [UInt32.toNat_sub]
        have h1 : (UInt32.ofNat at'.val).toNat = at'.val % 2 ^ 32 := UInt32.toNat_ofNat'
        have h2 : (UInt32.ofNat row.send.una.val).toNat = row.send.una.val % 2 ^ 32 := UInt32.toNat_ofNat'
        rw [h1, h2]
        omega
      by_cases heq : UInt32.ofNat row.send.una.val = UInt32.ofNat at'.val
      · simp [heq]
      · have hpos : 0 < at'.val - row.send.una.val := by
          by_contra h0; exact heq (congrArg UInt32.ofNat (by omega))
        rw [hsub]; simp only [hpos, decide_true, Bool.true_and]
        exact Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true (by omega)))
    have := le32_not_lt32_local hle32
    rw [hlt_at_una] at this; cases this
  have hbuf0 : row.send_buffer.len.val = 0 := (hfin_wf at' hfin_sent).2 hat_lt_una
  have hmax_le := hRows.send_max_le_buf i row hslot h4t
  rw [hfin_sent] at hmax_le
  have hnot_le_at : ¬ row.send.una.val ≤ at'.val := by omega
  simp only [hnot_le_at, ↓reduceIte, hbuf0, Nat.add_zero] at hmax_le
  have hiss_lt_una : row.send.iss.val < row.send.una.val := by
    by_contra hge
    have huna_eq_iss : row.send.una.val = row.send.iss.val := by omega
    have hsb := hrmi.send_buf_bytes h4t
    dsimp only at hsb
    rw [hfin_sent] at hsb
    simp only [hat_lt_una, ↓reduceIte, hbuf0, Nat.add_zero] at hsb
    have hoff0 : textStart row - (row.send.iss.val + 1) - 1 = 0 := by
      unfold textStart; omega
    have hwr0 : written (entries inc.log) = 0 := by
      unfold written; rw [hsb.1, hoff0]
    have hne := ourFinAcked_una_ne_iss_of_written_zero het0 hrmi.not_ended hwr0 hofa hsnd.1
    apply hne
    change (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.iss.val
    rw [hsnd.2.1, huna_eq_iss]
  have huna_eq_max_val : row.send.una.val = row.send.max.val := by
    unfold textStart at hmax_le; omega
  have huna_eq_max : row.send.una = row.send.max := UScalar.eq_of_val_eq huna_eq_max_val
  have hnxt_eq_una : row.send.next = row.send.una := UScalar.eq_of_val_eq (by omega)
  have hbuf_eq0 : row.send_buffer.len = 0#usize := UScalar.eq_of_val_eq hbuf0
  have hidle_ex := hNb.idle_deadlines_exact i row hslot
  have hka_far : row.keep_alive_at = seq.FAR := by
    cases hid : row.idle with
    | Off => exact (hidle_ex.2.2.1 hid).1
    | On =>
      have h1 := (hidle_ex.2.2.2.1 hid).1
      have hkd : keepAliveDeadline row = seq.FAR.val := by
        unfold keepAliveDeadline; simp [htw]
      exact UScalar.eq_of_val_eq (h1.trans hkd)
  have hidle_eq : row.timers.idle = row.user_timeout_at := by
    apply UScalar.eq_of_val_eq
    rw [hidle_ex.1, hka_far]
    have hfar : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
    have hb := row.user_timeout_at.hBounds; change row.user_timeout_at.val < 2 ^ 64 at hb
    omega
  have hrecv_fin : row.recv.fin = true := by
    obtain ⟨rs, _, _, _, _, hpf_eq, _⟩ := hrmi.rcv_sync h4t (by rw [htw]; intro h; cases h)
    unfold timeWait at htw_proto
    have hpf_some : (peerFinSeq inc.agreed inc.proto).isSome = true :=
      (Bool.and_eq_true _ _ |>.mp htw_proto).2
    rw [← hpf_eq]; exact hpf_some
  have hsnd_le : le32 (sndState inc.agreed inc.proto).una (sndState inc.agreed inc.proto).nxt = true := by
    rw [hsnd.2.1, hsnd.2.2.1, huna_eq_max_val]; unfold le32; simp
  exact ⟨huna_eq_max, hnxt_eq_una, hbuf_eq0, hka_far, hidle_eq, hrecv_fin, hsnd_le,
    hiss_lt_una, at', hfin_sent, hof_eq, hat_lt_una⟩

theorem timeWait_send_clean {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (htw : row.state = .TimeWait) :
    row.send.una = row.send.max ∧
    row.send.next = row.send.una ∧
    row.send_buffer.len = 0#usize ∧
    row.keep_alive_at = seq.FAR ∧
    row.timers.idle = row.user_timeout_at ∧
    row.recv.fin = true ∧
    le32 (sndState inc.agreed inc.proto).una (sndState inc.agreed inc.proto).nxt = true := by
  obtain ⟨una, next, empty, keepAlive, idle, fin, ordered, _, _⟩ :=
    timeWait_send_facts hR hRows hNb hact htw
  exact ⟨una, next, empty, keepAlive, idle, fin, ordered⟩

/-! ## `output.Conn.tick`, `alive.Conn.heard`, and `Tcp.tick_row_for_take` on live `TimeWait` -/

section liveTw
variable {B E : Type}
variable (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
variable (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Preservation predicate across `tick` and `heard` on a live `TimeWait` row:
every field read by `can_reopen_time_wait`, `reopen_from_time_wait`, or
non-reopen `TIME-WAIT` processing (except `now`, `owes`, `ack_owed`, `changed`,
`cold_mask`, `timers`, `ecn.timer_hold`, `keep_alive_*`, `probes_unanswered`,
`last_heard`, `user_timeout_at`) stays identical. -/
structure TwPreserved (r0 r1 : conn.Conn B E) (now1 : U64) : Prop where
  state : r1.state = conn.State.TimeWait
  now : r1.now = now1
  reports : r1.reports = r0.reports
  generation : r1.generation = r0.generation
  bound : r1.bound = r0.bound
  ends : r1.ends = r0.ends
  send : r1.send = r0.send
  recv : r1.recv = r0.recv
  ts_recent : r1.ts_recent = r0.ts_recent
  recv_cold : r1.recv_cold = r0.recv_cold
  agreed : r1.agreed = r0.agreed
  tos : r1.tos = r0.tos
  hop_limit : r1.hop_limit = r0.hop_limit
  nagle : r1.nagle = r0.nagle
  retrans : r1.retrans = r0.retrans
  user_timeout_ms : r1.user_timeout_ms = r0.user_timeout_ms
  keep_alive_ms : r1.keep_alive_ms = r0.keep_alive_ms
  cc : r1.cc = r0.cc
  opened : r1.opened = r0.opened
  reopen : r1.reopen = r0.reopen
  time_wait : r1.timers.time_wait = r0.timers.time_wait
  sacked : r1.sacked = r0.sacked
  idle : r1.idle = r0.idle
  ack_delay_ms : r1.ack_delay_ms = r0.ack_delay_ms
  challenge : r1.challenge = r0.challenge
  rtt : r1.rtt = r0.rtt
  rtt_config : r1.rtt_config = r0.rtt_config
  congestion : r1.congestion = r0.congestion
  karn : r1.karn = r0.karn
  send_cold : r1.send_cold = r0.send_cold
  last_ack_sent : r1.last_ack_sent = r0.last_ack_sent
  tx_base_sum : r1.tx_base_sum = r0.tx_base_sum
  tx_max_len : r1.tx_max_len = r0.tx_max_len
  reset : r1.reset = r0.reset
  ecn_enabled : r1.ecn.enabled = r0.ecn.enabled
  ecn_ece : r1.ecn.ece_owed = r0.ecn.ece_owed
  ecn_cwr : r1.ecn.cwr_owed = r0.ecn.cwr_owed
  ecn_red : r1.ecn.reduced_until = r0.ecn.reduced_until
  has_rx_ack_window : r1.has_rx_ack_window = r0.has_rx_ack_window
  last_rx_ack_window : r1.last_rx_ack_window = r0.last_rx_ack_window
  probe_answered : r1.probe_answered = r0.probe_answered
  ack_inactive : (r1.ack_owed = false ∧ r1.timers.ack = seq.FAR) ↔
    (r0.ack_owed = false ∧ r0.timers.ack = seq.FAR)
  settings : r1.settings = r0.settings
  send_buffer : r1.send_buffer = r0.send_buffer
  recv_buffer : r1.recv_buffer = r0.recv_buffer
  early : r1.early = r0.early
  tw_at_far : r1.tw_at_far = r0.tw_at_far
  probes_le : r1.probes_unanswered.val ≤ r0.probes_unanswered.val
  outstanding_since : r1.incarnation.outstanding_since = r0.incarnation.outstanding_since
  probe_clear : r0.incarnation.keep_alive_owed = .No → r1.incarnation.keep_alive_owed = .No
  /-- The last send time: only a sent segment writes it (`output.rs` `sent`). -/
  last_send : r1.incarnation.last_send = r0.incarnation.last_send
  /-- The ISN state: only planning the first SYN seats it. -/
  isn : r1.incarnation.isn = r0.incarnation.isn
  /-- The pending resend: no TIME-WAIT step writes it. -/
  resend : r1.incarnation.resend = r0.incarnation.resend
  /-- The `COLD_LIMITED` bit: no TIME-WAIT step writes it. -/
  cold_limited : (r1.cold_mask.val &&& conn.COLD_LIMITED.val) = (r0.cold_mask.val &&& conn.COLD_LIMITED.val)

theorem TwPreserved.trans {r0 r1 r2 : conn.Conn B E} {now1 : U64}
    (h1 : TwPreserved r0 r1 now1) (h2 : TwPreserved r1 r2 now1) :
    TwPreserved r0 r2 now1 :=
  { state := h2.state, now := h2.now,
    reports := h2.reports.trans h1.reports,
    generation := h2.generation.trans h1.generation,
    bound := h2.bound.trans h1.bound,
    ends := h2.ends.trans h1.ends,
    send := h2.send.trans h1.send,
    recv := h2.recv.trans h1.recv,
    ts_recent := h2.ts_recent.trans h1.ts_recent,
    recv_cold := h2.recv_cold.trans h1.recv_cold,
    agreed := h2.agreed.trans h1.agreed,
    tos := h2.tos.trans h1.tos,
    hop_limit := h2.hop_limit.trans h1.hop_limit,
    nagle := h2.nagle.trans h1.nagle,
    retrans := h2.retrans.trans h1.retrans,
    user_timeout_ms := h2.user_timeout_ms.trans h1.user_timeout_ms,
    keep_alive_ms := h2.keep_alive_ms.trans h1.keep_alive_ms,
    cc := h2.cc.trans h1.cc,
    opened := h2.opened.trans h1.opened,
    reopen := h2.reopen.trans h1.reopen,
    time_wait := h2.time_wait.trans h1.time_wait,
    sacked := h2.sacked.trans h1.sacked,
    idle := h2.idle.trans h1.idle,
    ack_delay_ms := h2.ack_delay_ms.trans h1.ack_delay_ms,
    challenge := h2.challenge.trans h1.challenge,
    rtt := h2.rtt.trans h1.rtt,
    rtt_config := h2.rtt_config.trans h1.rtt_config,
    congestion := h2.congestion.trans h1.congestion,
    karn := h2.karn.trans h1.karn,
    send_cold := h2.send_cold.trans h1.send_cold,
    last_ack_sent := h2.last_ack_sent.trans h1.last_ack_sent,
    tx_base_sum := h2.tx_base_sum.trans h1.tx_base_sum,
    tx_max_len := h2.tx_max_len.trans h1.tx_max_len,
    reset := h2.reset.trans h1.reset,
    ecn_enabled := h2.ecn_enabled.trans h1.ecn_enabled,
    ecn_ece := h2.ecn_ece.trans h1.ecn_ece,
    ecn_cwr := h2.ecn_cwr.trans h1.ecn_cwr,
    ecn_red := h2.ecn_red.trans h1.ecn_red,
    has_rx_ack_window := h2.has_rx_ack_window.trans h1.has_rx_ack_window,
    last_rx_ack_window := h2.last_rx_ack_window.trans h1.last_rx_ack_window,
    probe_answered := h2.probe_answered.trans h1.probe_answered,
    ack_inactive := h2.ack_inactive.trans h1.ack_inactive,
    settings := h2.settings.trans h1.settings,
    send_buffer := h2.send_buffer.trans h1.send_buffer,
    recv_buffer := h2.recv_buffer.trans h1.recv_buffer,
    early := h2.early.trans h1.early,
    tw_at_far := h2.tw_at_far.trans h1.tw_at_far
    probes_le := h2.probes_le.trans h1.probes_le
    outstanding_since := h2.outstanding_since.trans h1.outstanding_since,
    probe_clear := fun clear => h2.probe_clear (h1.probe_clear clear),
    last_send := h2.last_send.trans h1.last_send, isn := h2.isn.trans h1.isn,
    resend := h2.resend.trans h1.resend,
    cold_limited := h2.cold_limited.trans h1.cold_limited }

theorem reopen_ack_inactive {B E : Type} {row : conn.Conn B E}
    (seg : arrive.Seg) (can : canReopenTw row seg = true) :
    row.ack_owed = false ∧ row.timers.ack = seq.FAR := by
  have scope := (Bool.and_eq_true_iff.mp can).1
  simp only [reopenTwScope, TcpLayerTier1.timeWaitSynScope, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at scope
  exact scope.1.1.1.1.1.1.2

/-- The native reopen saves the probe state carried by the live TIME-WAIT row. -/
theorem TwPreserved.saved_probe_clear {r0 live opened : conn.Conn B E} {now : U64}
    {read : core.convert.AsRef B (Slice U8)} {write : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful read write} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {saved : conn.Incarnation}
    (kept : TwPreserved r0 live now)
    (frame : ReopenNativeFacts lwB live opened decoded seg ends now)
    (stored : opened.reopen.saved = some saved)
    (clear : r0.incarnation.keep_alive_owed = .No) : saved.keep_alive_owed = .No :=
  frame.saved_probe_clear stored (kept.probe_clear clear)

theorem TwPreserved.reopen_scope_eq {r0 r1 : conn.Conn B E} {now1 : U64}
    (pres : TwPreserved r0 r1 now1) (tw : r0.state = .TimeWait) (seg : arrive.Seg) :
    reopenTwScope r1 seg = reopenTwScope r0 seg := by
  have quiet :
      (!r1.incarnation.ack_owed && decide (r1.incarnation.timers.ack = seq.FAR)) =
        (!r0.incarnation.ack_owed && decide (r0.incarnation.timers.ack = seq.FAR)) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] using pres.ack_inactive
  have state : r1.incarnation.state = r0.incarnation.state := pres.state.trans tw.symm
  have send : r1.incarnation.send = r0.incarnation.send := pres.send
  unfold reopenTwScope TcpLayerTier1.timeWaitSynScope
  rw [state, quiet, pres.recv_buffer, pres.send_buffer, pres.early, pres.sacked, send]

theorem TwPreserved.reopen_freshness_eq {r0 r1 : conn.Conn B E} {now1 : U64}
    (pres : TwPreserved r0 r1 now1) (seg : arrive.Seg) :
    TcpLayerTier1.timeWaitSynFresh r1 seg = TcpLayerTier1.timeWaitSynFresh r0 seg := by
  have recv : r1.incarnation.recv = r0.incarnation.recv := pres.recv
  have agreed : r1.incarnation.agreed = r0.incarnation.agreed := pres.agreed
  have recent : r1.incarnation.ts_recent = r0.incarnation.ts_recent := pres.ts_recent
  unfold TcpLayerTier1.timeWaitSynFresh TcpLayerTier1.rowTsForNew
  rw [pres.settings, recv, agreed, recent]

theorem TwPreserved.reopen_eq {r0 r1 : conn.Conn B E} {now1 : U64}
    (pres : TwPreserved r0 r1 now1) (tw : r0.state = .TimeWait) (seg : arrive.Seg) :
    canReopenTw r1 seg = canReopenTw r0 seg := by
  unfold canReopenTw
  rw [pres.reopen_scope_eq tw seg, pres.reopen_freshness_eq seg]

theorem TwPreserved.can_reopen {r0 r1 : conn.Conn B E} {now1 : U64}
    (pres : TwPreserved r0 r1 now1) (tw : r0.state = .TimeWait) (seg : arrive.Seg)
    (can : canReopenTw r0 seg = true) : canReopenTw r1 seg = true :=
  (pres.reopen_eq tw seg).trans can

theorem TwPreserved.cannot_reopen {r0 r1 : conn.Conn B E} {now1 : U64}
    (pres : TwPreserved r0 r1 now1) (tw : r0.state = .TimeWait) (seg : arrive.Seg)
    (cannot : canReopenTw r0 seg = false) : canReopenTw r1 seg = false :=
  (pres.reopen_eq tw seg).trans cannot

theorem reopen_timestamps_readback
    {read : core.convert.AsRef B (Slice U8)} {write : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful read write}
    {row live next : conn.Conn B E} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (frame : TwPreserved row live now)
    (opened : ReopenNativeFacts lwB live next decoded seg ends now)
    {prior : List (Ev Msg)} (syn : Rx) (more : RecvMore)
    (ts : row.settings.offer_timestamps = (Settings.read {} (entries prior)).timestamps) :
    next.settings.offer_timestamps =
      (Settings.read {} (entries (reopenCarried prior syn more))).timestamps := by
  have native := congrArg conn.Settings.offer_timestamps (opened.settings.trans frame.settings)
  have model := congrArg Settings.timestamps (reopenCarried_read {} prior syn more)
  exact native.trans (ts.trans model.symm)

theorem reopen_no_send_room_of_zero
    (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (segment : TcpProtoSpec.Segment) (length : Usize)
    (rep : TcpSegmentRfc.Rep decoded.options segment.options)
    (decodedSeg : arrive.seg_of decoded length = ok seg)
    (zero : min (TcpLayerTier1.peerSendMss row.ends.network decoded.options.mss)
        (TcpLayerTier1.ownMss row.ends.network) -
      (if row.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) = 0) :
    noSendRoom (tsUsedWith row.settings.offer_timestamps segment) segment = true := by
  have localRoom : 12 < TcpLayerTier1.ownMss row.ends.network := by
    cases row.ends.network <;> simp [TcpLayerTier1.ownMss, conn.MSS_V4, conn.MSS_V6]
  have reduction : (if row.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) ≤ 12 := by
    split <;> omega
  cases mss : decoded.options.mss with
  | none =>
    have defaultRoom : 12 < TcpLayerTier1.peerSendMss row.ends.network none := by
      cases row.ends.network <;> simp [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4, conn.DEFAULT_MSS_V6]
    rw [mss] at zero
    omega
  | some mssValue =>
    obtain ⟨mssMember, timestampPresent⟩ :=
      TcpLayerDispatch.decoded_mss_ts decoded segment length seg rep decodedSeg
    refine List.any_eq_true.mpr ⟨mssValue.val, mssMember mssValue mss, decide_eq_true ?_⟩
    rw [mss] at zero
    change min mssValue.val (TcpLayerTier1.ownMss row.ends.network) - _ = 0 at zero
    unfold synHdrSize tsUsedWith
    by_cases stamps : (row.settings.offer_timestamps && seg.stamps.isSome) = true
    · obtain ⟨offer, present⟩ := Bool.and_eq_true_iff.mp stamps
      have nonempty : segment.tsValues.isEmpty = false := by
        cases values : segment.tsValues with
        | nil => exact absurd values (timestampPresent present)
        | cons => rfl
      simp only [nonempty, offer, Bool.not_false, Bool.and_self, ↓reduceIte]
      simp only [stamps, ↓reduceIte] at zero
      omega
    · simp only [stamps, Bool.false_eq_true, ↓reduceIte] at zero
      split <;> omega

theorem tickAck_inactive (owed : Bool) (timer now : U64) :
    let due := decide (timer.val < seq.FAR.val ∧ timer.val ≤ now.val)
    (((if due then true else owed) = false) ∧
      ((if due then seq.FAR else timer) = seq.FAR)) ↔
    (owed = false ∧ timer = seq.FAR) := by
  by_cases due : timer.val < seq.FAR.val ∧ timer.val ≤ now.val
  · have armed : timer ≠ seq.FAR := by
      intro equal
      rw [equal] at due
      exact Nat.lt_irrefl _ due.1
    simp [due, armed]
  · simp [due]

theorem timeWaitFarGuard_false {B E : Type} {row : conn.Conn B E} {now : U64}
    (tw : row.state = .TimeWait) (notDue : isTimeWaitDue row now = false) :
    (decide (now = seq.FAR) && row.tw_at_far) = false := by
  simp only [isTimeWaitDue, tw, Bool.true_and, Bool.or_eq_false_iff] at notDue
  exact notDue.2

private theorem seq_reached_eq (a now : U64) :
    seq.reached a now = ok (decide (a.val < seq.FAR.val ∧ a.val ≤ now.val)) := by
  unfold seq.reached
  by_cases h1 : a < seq.FAR <;> by_cases h2 : now ≥ a
  · have h1v : a.val < seq.FAR.val := h1; have h2v : a.val ≤ now.val := h2; simp [h1, h2, h1v, h2v]
  · have h2v : ¬ (a.val ≤ now.val) := h2; simp [h1, h2, h2v]
  · have h1v : ¬ (a.val < seq.FAR.val) := h1; simp [h1, h2, h1v]
  · have h1v : ¬ (a.val < seq.FAR.val) := h1; simp [h1, h2, h1v]

theorem arrive_row_with_time_wait_reduce (row live : conn.Conn B E)
    (key : Array U8 32#usize) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (net : fictionet_proto_tcp.segment.Network)
    (ends : conn.Ends) (ce : Bool) (now : U64)
    (time : row.now = now) (state : live.incarnation.state = .TimeWait)
    (notDue : isTimeWaitDue live now = false)
    (findEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (tick : (if decide (row.incarnation.timers.wake.val < seq.FAR.val ∧ row.incarnation.timers.wake.val ≤ now.val)
      then output.Conn.tick iR iM eR eM { row with now := now } now
      else ok { row with now := now }) = ok live) :
    arrive_row_with iR iM eR eM row key decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce now =
    arrive.Conn.arrive_open_with iR iM eR eM live decoded seg bytes ends ce now := by
  unfold arrive_row_with
  have clock : (if now > row.now then ok now else ok row.now) = ok now := by
    rw [time]; simp
  rw [clock, bind_ok, seq_reached_eq, bind_ok, tick, bind_ok, state]
  simp only [timeWaitFarGuard_false state notDue, Bool.false_eq_true, ↓reduceIte, findEnds, bind_ok]

theorem tick_timeWait_live_spec (c : conn.Conn B E) (now1 : U64)
    (htw : c.incarnation.state = conn.State.TimeWait)
    (hnot_tw : isTimeWaitDue c now1 = false)
    (hnot_idle : ¬ (c.incarnation.timers.idle.val < seq.FAR.val ∧ c.incarnation.timers.idle.val ≤ now1.val))
    (hidle_ut : c.incarnation.timers.idle = c.incarnation.user_timeout_at)
    (hka_far : c.incarnation.keep_alive_at = seq.FAR)
    (hUnarmed : c.incarnation.timers.retransmit = seq.FAR) :
    ∃ c1, output.Conn.tick iR iM eR eM { c with now := now1 } now1 = ok c1 ∧
      TwPreserved c c1 now1 ∧
      c1.incarnation.keep_alive_at = seq.FAR ∧
      c1.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
      c1.incarnation.timers.idle = c.incarnation.timers.idle ∧
      isTimeWaitDue c1 now1 = false ∧
      ¬ (c1.incarnation.timers.idle.val < seq.FAR.val ∧ c1.incarnation.timers.idle.val ≤ now1.val) ∧
      (c.incarnation.timers.retransmit = seq.FAR → c1.incarnation.timers.retransmit = seq.FAR) ∧
      (c1.incarnation.timers.retransmit.val < seq.FAR.val ∧
        c1.incarnation.timers.retransmit.val ≤ now1.val → c1.incarnation.ecn.timer_hold = true) := by
  unfold output.Conn.tick
  have hngt : ¬ (now1 > now1) := by intro h; have : now1.val < now1.val := h; omega
  simp only [hngt, ↓reduceIte, bind_ok]
  rw [time_wait_due_spec, bind_ok]
  have htw_f : isTimeWaitDue { c with now := now1 } now1 = false := hnot_tw
  simp only [htw_f, seq_reached_eq, bind_ok]
  by_cases hwake : c.incarnation.timers.wake.val < seq.FAR.val ∧ c.incarnation.timers.wake.val ≤ now1.val
  · simp only [hwake, decide_true, ↓reduceIte, Bool.false_eq_true]
    have hnot_ut : ¬ (c.incarnation.user_timeout_at.val < seq.FAR.val ∧ c.incarnation.user_timeout_at.val ≤ now1.val) := by
      rwa [← hidle_ut]
    have hidle_due : alive.Conn.idle_due iR iM eR eM { c with owes := true, now := now1 } now1 =
        ok (false, { c with owes := true, now := now1 }) := by
      unfold alive.Conn.idle_due
      cases hpa : c.incarnation.probe_answered <;>
        simp [htw, seq.sub0, seq_reached_eq, hnot_idle, hnot_ut, hka_far]
      all_goals rw [← htw, ← hka_far]
    rw [hidle_due, bind_ok]
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, seq_reached_eq, bind_ok,
      and_self, decide_true]
    have noRetry : ¬ (c.incarnation.timers.retransmit.val < seq.FAR.val ∧
        c.incarnation.timers.retransmit.val ≤ now1.val) := by
      rw [hUnarmed]
      exact fun due => Nat.lt_irrefl _ due.1
    have noRetry' : ¬ (decide (c.incarnation.timers.retransmit.val < seq.FAR.val ∧
        c.incarnation.timers.retransmit.val ≤ now1.val) = true) := by
      simpa only [decide_eq_true_eq] using noRetry
    rw [ite_eq_right noRetry', bind_ok]
    set s2 : conn.Conn B E := { c with owes := true, now := now1 } with hs2def
    have htp2 : TwPreserved c s2 now1 :=
      ⟨htw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl, rfl, rfl, rfl⟩
    set b4 := if decide (s2.incarnation.timers.ack.val < seq.FAR.val ∧ s2.incarnation.timers.ack.val ≤ now1.val) = true then true else s2.incarnation.ack_owed
    set i1 := if decide (s2.incarnation.timers.ack.val < seq.FAR.val ∧ s2.incarnation.timers.ack.val ≤ now1.val) = true then seq.FAR else s2.incarnation.timers.ack
    have hb4i1 : (if decide (s2.incarnation.timers.ack.val < seq.FAR.val ∧ s2.incarnation.timers.ack.val ≤ now1.val) = true then ok (true, seq.FAR)
        else ok (s2.incarnation.ack_owed, s2.incarnation.timers.ack)) = ok (b4, i1) := by
      by_cases h : s2.incarnation.timers.ack.val < seq.FAR.val ∧ s2.incarnation.timers.ack.val ≤ now1.val <;> simp [b4, i1, h]
    simp only [and_self, decide_true, ↓reduceIte, hb4i1, bind_ok, uncurry_apply_pair]
    have hunsent : ∃ u : U64, conn.Conn.unsent iR iM eR eM
        { s2 with incarnation.ack_owed := b4, incarnation.timers := { s2.incarnation.timers with ack := i1 } } = ok u := by
      unfold conn.Conn.unsent seq.sub0; simp [lift]
    obtain ⟨u, hu⟩ := hunsent
    rw [hu, bind_ok]
    have hst2 : s2.incarnation.state = conn.State.TimeWait := htp2.state
    rw [hst2]
    simp only [bind_ok, uncurry_apply_pair]
    set i3 := if (decide (s2.incarnation.timers.persist.val < seq.FAR.val ∧ s2.incarnation.timers.persist.val ≤ now1.val) &&
      (((u = 0#u64) || (s2.incarnation.send.max != s2.incarnation.send.una)) || false)) = true then seq.FAR else s2.incarnation.timers.persist
    have hi3 : (if (decide (s2.incarnation.timers.persist.val < seq.FAR.val ∧ s2.incarnation.timers.persist.val ≤ now1.val) &&
        (((u = 0#u64) || (s2.incarnation.send.max != s2.incarnation.send.una)) || false)) = true then ok seq.FAR else ok s2.incarnation.timers.persist) = ok i3 := by
      by_cases h : (decide (s2.incarnation.timers.persist.val < seq.FAR.val ∧ s2.incarnation.timers.persist.val ≤ now1.val) &&
        (((u = 0#u64) || (s2.incarnation.send.max != s2.incarnation.send.una)) || false)) = true
      · simp only [i3, h, ↓reduceIte]
      · simp only [i3, h, Bool.false_eq_true, ↓reduceIte]
    rw [hi3, bind_ok]
    obtain ⟨w, hw, _⟩ := timers_settle_spec { s2.incarnation.timers with persist := i3, ack := i1 }
    rw [hw, bind_ok]
    refine ⟨_, rfl,
      ⟨rfl, htp2.now, htp2.reports, htp2.generation, htp2.bound, htp2.ends, htp2.send, htp2.recv,
       htp2.ts_recent, htp2.recv_cold, htp2.agreed, htp2.tos, htp2.hop_limit, htp2.nagle,
       htp2.retrans, htp2.user_timeout_ms, htp2.keep_alive_ms, htp2.cc, htp2.opened, htp2.reopen,
       htp2.time_wait, htp2.sacked, htp2.idle, htp2.ack_delay_ms, htp2.challenge, htp2.rtt,
       htp2.rtt_config, htp2.congestion, htp2.karn, htp2.send_cold, htp2.last_ack_sent,
       htp2.tx_base_sum, htp2.tx_max_len, htp2.reset, htp2.ecn_enabled, htp2.ecn_ece,
       htp2.ecn_cwr, htp2.ecn_red, htp2.has_rx_ack_window, htp2.last_rx_ack_window,
       htp2.probe_answered, ?_, htp2.settings, htp2.send_buffer, htp2.recv_buffer, htp2.early,
       htp2.tw_at_far, htp2.probes_le, htp2.outstanding_since, htp2.probe_clear, htp2.last_send, htp2.isn, htp2.resend, htp2.cold_limited⟩,
      hka_far, rfl, rfl, ?_, hnot_idle, id, fun due => (noRetry due).elim⟩
    · exact (tickAck_inactive s2.incarnation.ack_owed s2.incarnation.timers.ack now1).trans htp2.ack_inactive
    · have original :
          (decide (c.incarnation.timers.time_wait.val < seq.FAR.val) &&
              decide (c.incarnation.timers.time_wait.val ≤ now1.val) ||
            decide (now1 = seq.FAR) && c.incarnation.tw_at_far) = false := by
        simpa only [isTimeWaitDue, show c.state = .TimeWait from htw, Bool.true_and] using hnot_tw
      change (decide (s2.incarnation.timers.time_wait.val < seq.FAR.val) &&
              decide (s2.incarnation.timers.time_wait.val ≤ now1.val) ||
            decide (now1 = seq.FAR) && s2.incarnation.tw_at_far) = false
      have far : s2.incarnation.tw_at_far = c.incarnation.tw_at_far := htp2.tw_at_far
      have wait : s2.incarnation.timers.time_wait = c.incarnation.timers.time_wait := htp2.time_wait
      rwa [far, wait]
  · simp only [hwake, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨{ c with now := now1 }, rfl, ⟨htw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl, rfl, rfl, rfl⟩, hka_far, rfl, rfl, hnot_tw, hnot_idle, id,
      fun due => (Nat.lt_irrefl _ (hUnarmed ▸ due.1)).elim⟩

private theorem idle_on_spec_local (c : conn.Conn B E) :
    alive.Conn.idle_on iR iM eR eM c =
      ok (match c.incarnation.idle with | .Off => false | .On => true) := by
  unfold alive.Conn.idle_on; cases hid : c.incarnation.idle <;> simp [hid]

theorem heard_timeWait_live_spec (c : conn.Conn B E) (now1 : U64)
    (htw : c.incarnation.state = conn.State.TimeWait) (hnow : c.now = now1) :
    ∃ c2, alive.Conn.heard iR iM eR eM c now1 = ok c2 ∧
      TwPreserved c c2 now1 := by
  unfold alive.Conn.heard
  rw [idle_on_spec_local, bind_ok]
  cases hid : c.incarnation.idle with
  | Off =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨c, rfl, ⟨htw, hnow, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl, rfl, rfl, rfl⟩⟩
  | On =>
    simp only [↓reduceIte]
    let c_h : conn.Conn B E :=
      { c with
        incarnation.keep_alive_owed := conn.KeepAlive.No,
        incarnation.probes_unanswered := 0#u8,
        incarnation.last_heard := now1,
        incarnation.keep_alive_from := now1 }
    obtain ⟨idl, w, harm, -, -⟩ := arm_idle_general_spec iR iM eR eM c_h
    exact ⟨_, harm, ⟨htw, hnow, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.zero_le _, rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩⟩

end liveTw

/-- `Tcp.tick_row_for_take` on a live `TimeWait` row (`isTimeWaitDue = false`,
`timers.idle` not due, `send.una = send.max`, `keep_alive_at = FAR`) returns
`(false, { s with rows := rows1 })` updating only slot `at_` to `row1`. -/
theorem tick_row_for_take_timeWait_live_spec {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (at_ : Usize) (row : conn.Conn Bf Rn) (now1 : U64)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row))
    (htw : row.incarnation.state = conn.State.TimeWait)
    (hnow : row.now.val ≤ now1.val)
    (hnot_tw : isTimeWaitDue row now1 = false)
    (hnot_idle : ¬ (row.incarnation.timers.idle.val < seq.FAR.val ∧ row.incarnation.timers.idle.val ≤ now1.val))
    (hidle_ut : row.incarnation.timers.idle = row.incarnation.user_timeout_at)
    (hka_far : row.incarnation.keep_alive_at = seq.FAR)
    (hUnarmed : row.incarnation.timers.retransmit = seq.FAR)
    (hrep_sound : row.reports.pending = true → s.reports_owed = true)
    (hadv_sound : row.retrans.negative_advice_owed = true → s.advice_owed = true) :
    ∃ row1 rows1,
      Tcp.tick_row_for_take mem s at_ now1 = ok (false, { s with rows := rows1 }) ∧
      TwPreserved row row1 now1 ∧
      row1.keep_alive_at = seq.FAR ∧
      row1.user_timeout_at = row.incarnation.user_timeout_at ∧
      row1.timers.idle = row.incarnation.timers.idle ∧
      isTimeWaitDue row1 now1 = false ∧
      ¬ (row1.timers.idle.val < seq.FAR.val ∧ row1.timers.idle.val ≤ now1.val) ∧
      (row.incarnation.timers.retransmit = seq.FAR → row1.incarnation.timers.retransmit = seq.FAR) ∧
      (row1.incarnation.timers.retransmit.val < seq.FAR.val ∧
        row1.incarnation.timers.retransmit.val ≤ now1.val → row1.incarnation.ecn.timer_hold = true) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows1 =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows1 at_ = ok (some row1) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows1 j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      ∃ back, mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back) ∧
        rows1 = back (some row1) ∧
        TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 row1 := by
  obtain ⟨o, back, ho, hrm⟩ := laws.rows.1 s.rows at_
  rw [hrow] at ho; obtain rfl := Result.ok_injective ho
  have hupd := laws.rows.2.1 s.rows at_ row back hrm
  have htw_far_f := timeWaitFarGuard_false htw hnot_tw
  have hrow1 : ∃ row1,
      (do
        let b ← seq.reached row.incarnation.timers.wake now1
        if b then
          output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now1 } now1
        else if (now1 = seq.FAR) && row.incarnation.tw_at_far then
          output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now1 } now1
        else ok { row with now := now1 }) = ok row1 ∧
      TwPreserved row row1 now1 ∧
      row1.keep_alive_at = seq.FAR ∧
      row1.user_timeout_at = row.incarnation.user_timeout_at ∧
      row1.timers.idle = row.incarnation.timers.idle ∧
      isTimeWaitDue row1 now1 = false ∧
      ¬ (row1.timers.idle.val < seq.FAR.val ∧ row1.timers.idle.val ≤ now1.val) ∧
      (row.incarnation.timers.retransmit = seq.FAR → row1.incarnation.timers.retransmit = seq.FAR) ∧
      (row1.incarnation.timers.retransmit.val < seq.FAR.val ∧
        row1.incarnation.timers.retransmit.val ≤ now1.val → row1.incarnation.ecn.timer_hold = true) := by
    rw [seq_reached_eq, bind_ok]
    by_cases hw : row.incarnation.timers.wake.val < seq.FAR.val ∧ row.incarnation.timers.wake.val ≤ now1.val
    · simp only [hw, decide_true, ↓reduceIte]
      exact tick_timeWait_live_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        row now1 htw hnot_tw hnot_idle hidle_ut hka_far hUnarmed
    · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte, htw_far_f]
      exact ⟨{ row with now := now1 }, rfl, ⟨htw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, id, rfl, rfl, rfl, rfl⟩, hka_far, rfl, rfl, hnot_tw, hnot_idle, id,
      fun due => (Nat.lt_irrefl _ (hUnarmed ▸ due.1)).elim⟩
  obtain ⟨row1, hrun1, htp1, hka1, hut1, hid1, hntw1, hnidl1, farRto, heldRto⟩ := hrow1
  obtain ⟨hcnt1, hrow_upd1⟩ := hupd row1
  have clock : (if now1 > row.now then now1 else row.now) = now1 := by
    by_cases later : now1 > row.now
    · simp [later]
    · have upper : now1.val ≤ row.now.val := Nat.le_of_not_gt later
      have equal : row.now = now1 := UScalar.eq_of_val_eq (Nat.le_antisymm hnow upper)
      simp [later, equal]
  have run : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 row1 := by
    unfold TcpLayerTopTimersTickTake.TickRun
    rw [clock]
    have notFar : ¬ (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
      intro late
      have far : row.tw_at_far = true := late.2
      simp [late.1, far] at htw_far_f
    have execution := hrun1
    rw [seq_reached_eq, bind_ok] at execution
    by_cases reaches : row.incarnation.timers.wake.val < seq.FAR.val ∧
        row.incarnation.timers.wake.val ≤ now1.val
    · have due : row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val :=
        ⟨reaches.2, reaches.1⟩
      have awake : (row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true) := Or.inl due
      simp only [awake, ↓reduceIte]
      simpa only [reaches, true_and, decide_true, ↓reduceIte] using execution
    · have due : ¬ (row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) := by
        exact fun h => reaches ⟨h.2, h.1⟩
      simp only [due, notFar, or_self, ↓reduceIte]
      simp only [reaches, false_and, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, htw_far_f] at execution
      exact (Result.ok_injective execution).symm
  refine ⟨row1, back (some row1), ?_, htp1, hka1, hut1, hid1, hntw1, hnidl1, farRto, heldRto,
    hcnt1, by simpa using hrow_upd1 at_, (fun j hj => by simpa [hj] using hrow_upd1 j),
    back, hrm, rfl, run⟩
  unfold Tcp.tick_row_for_take
  rw [hrm, bind_ok]
  simp only [htw, bind_ok, uncurry_apply_pair]
  have hrow_tw : ({ row with now := now1 } : conn.Conn Bf Rn) =
      { row with incarnation.state := conn.State.TimeWait, now := now1 } := by
    rw [← htw]
  have hi_res : (if now1 > row.now then ok now1 else ok row.now) = ok now1 := by
    by_cases hgt : now1 > row.now
    · simp [hgt]
    · have hle : now1.val ≤ row.now.val := by have : ¬ row.now.val < now1.val := hgt; omega
      simp only [hgt, ↓reduceIte]; exact congrArg ok (UScalar.eq_of_val_eq (by omega))
  simp only [uncurry_apply_pair, hi_res, bind_ok]
  have hrep_eq : row1.reports.pending = row.reports.pending := by rw [htp1.reports]
  have hadv_eq : row1.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed :=
    congrArg conn.RetransLimits.negative_advice_owed htp1.retrans
  rw [hrow_tw] at hrun1
  have hState : row1.incarnation.state = .TimeWait := htp1.state
  have heta : ({ row1 with incarnation.state := conn.State.TimeWait } : conn.Conn Bf Rn) = row1 := by
    rw [← hState]
  rw [seq_reached_eq, bind_ok] at hrun1 ⊢
  by_cases hw : row.incarnation.timers.wake.val < seq.FAR.val ∧ row.incarnation.timers.wake.val ≤ now1.val
  · simp only [hw, decide_true, ↓reduceIte] at hrun1 ⊢
    rw [hrun1, bind_ok, hState]; simp only [bind_ok, htw]
    cases hpend : row1.reports.pending <;> cases hadv : row1.incarnation.retrans.negative_advice_owed
    · simp [heta, hpend, hadv]
    · have hs_adv : s.advice_owed = true := hadv_sound (hadv_eq ▸ hadv)
      simp [heta, hpend, hadv, hs_adv]
    · have hs_owed : s.reports_owed = true := hrep_sound (hrep_eq ▸ hpend)
      simp [heta, hpend, hadv, hs_owed]
    · have hs_owed : s.reports_owed = true := hrep_sound (hrep_eq ▸ hpend)
      have hs_adv : s.advice_owed = true := hadv_sound (hadv_eq ▸ hadv)
      simp [heta, hpend, hadv, hs_owed, hs_adv]
  · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte, htw_far_f] at hrun1 ⊢
    rw [hrun1, bind_ok, hState]; simp only [bind_ok, htw]
    cases hpend : row1.reports.pending <;> cases hadv : row1.incarnation.retrans.negative_advice_owed
    · simp [heta, hpend, hadv]
    · have hs_adv : s.advice_owed = true := hadv_sound (hadv_eq ▸ hadv)
      simp [heta, hpend, hadv, hs_adv]
    · have hs_owed : s.reports_owed = true := hrep_sound (hrep_eq ▸ hpend)
      simp [heta, hpend, hadv, hs_owed]
    · have hs_owed : s.reports_owed = true := hrep_sound (hrep_eq ▸ hpend)
      have hs_adv : s.advice_owed = true := hadv_sound (hadv_eq ▸ hadv)
      simp [heta, hpend, hadv, hs_owed, hs_adv]

#print axioms TcpLayerTopCloseArriveCommon.decode_ok_spec_facts
#print axioms TcpLayerTopCloseArriveCommon.decode_received_ok_spec_facts
#print axioms TcpLayerTopCloseArriveCommon.below_transport_exact
#print axioms TcpLayerTopCloseArriveCommon.timeWait_send_clean
#print axioms TcpLayerTopCloseArriveCommon.tick_row_for_take_timeWait_live_spec

end TcpLayerTopCloseArriveCommon
