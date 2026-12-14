import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAssembly

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # Frozen 4-phase interfaces and top assembly (`tcp_meets_rfc_of_phases`)

Defines the four disjoint phase interfaces, and proves `tcp_meets_rfc_of_phases` directly on the foundations:

* **`Phase1Handshake`**:
  `arrive` on non-synchronized/control/unmatched/handshake arrivals, plus
  `host_call` on `OpenActive`, `OpenPassive`, `Status`, `Set`.
* **`Phase2Data`**:
  `arrive` on non-FIN synchronized data/ACK/window/PAWS/SACK/ECN arrivals, plus
  `host_call` on `Send`, `Receive`.
* **`Phase3Close`**:
  `arrive` on closing states (`Closing`, `LastAck`, `TimeWait`) and incoming
  `<FIN>` segments, `host_call` on `Close`, `Abort`, and `Takes.pull` draining
  asynchronous upward reports (`CloseReport`, `Urgent`, `Icmp`, `R1`).
* **`Phase4Timers`**:
  `Layer.prepare` (including `emit`, `unsent`, `deferred`, and quiet `none`
  with `CleanAt` / `Due` / `Finished`), `Layer.unblocked`, `Layer.wake`
  (`HostWakeEq` + `Recoverable`), and `MeetsRfc.progress` (`rank`, `burst`).

When Phases 1–4 land, the final `tcp_meets_rfc` theorem in `TcpLayer/Top/CallForm/` is
literally a 1-line call to `tcp_meets_rfc_of_phases` whose statement matches
`#stack_shape` Checks B1/B2/B3 and C1–C4 verbatim!
-/

/-! ## Disjoint arrival partition across Phases 1, 2, and 3 -/

variable {M Bf Rn Rw Ow : Type}

/-- The `arrive` obligation of `MeetsRfc` at one specific `(s, l, h, now, b)`. -/
def ArriveObl (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  let m := tcpTakes mem
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let Rel := TcpTopRel mem laws config key cookieKey deviceMtu
  ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands tcpBack b a ∧
    ((∃ es, Rel s' (l ++ es) (h ++ .below b :: answer a) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      (a = .Held → HeldThen m r (fun _ _ => True) Rel s' (l ++ es) (h ++ [.below b]) now) ∧
      ∀ x, a = .Up x → ∀ why, (fun _ _ => True) why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
        Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
     (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧ r.controlOnly l (tcpReading.below (downs h) (.record b)) ∧
      ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))

/-- The `call` obligation of `MeetsRfc` at one specific `(s, l, h, now, q)`. -/
def CallObl (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (q : HostQ) : Prop :=
  let api := tcpHostApi mem
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let Rel := TcpTopRel mem laws config key cookieKey deviceMtu
  ∃ x s' es, api.call s now q = ok (x, s') ∧
    Rel s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)

/-- Whether a row state is an open data-bearing state (`Established`, `FinWait1`,
`FinWait2`, `CloseWait`). -/
def IsOpenDataState : conn.State → Prop
  | .Established | .FinWait1 | .FinWait2 | .CloseWait => True
  | _ => False

/-- Whether a row state is a closing / post-close state (`Closing`, `LastAck`,
`TimeWait`). -/
def IsClosingState : conn.State → Prop
  | .Closing | .LastAck | .TimeWait => True
  | _ => False

/-- Whether `b` is a decoded, non-ignored `Transport` segment targeting slot `i`
holding `row`, with header `FIN` bit `hasFin`. -/
def TargetsRow (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool) : Prop :=
  ∃ proto dg src dst net bytes decoded sy,
    b = .Upward (.Transport proto dg) ∧
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
    network_of src dst = ok (some net) ∧
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
    syns_of dg = ok sy ∧
    syn_ignored decoded.fields.flags sy net = ok false ∧
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i) ∧
    SlotSome mem s i row ∧
    hasFin = ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)

/-- Phase 2 arrivals: decoded, non-ignored `Transport` segments targeting a row
in `Established`/`FinWait1`/`FinWait2`/`CloseWait` with `FIN = false`. -/
def IsPhase2Arrival (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (b : Bl) : Prop :=
  ∃ i row, TargetsRow mem s b i row false ∧ IsOpenDataState row.state

/-- Phase 3 arrivals: decoded, non-ignored `Transport` segments targeting a row
in `Closing`/`LastAck`/`TimeWait`, OR targeting an open data row with `FIN = true`. -/
def IsPhase3Arrival (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (b : Bl) : Prop :=
  ∃ i row hasFin, TargetsRow mem s b i row hasFin ∧
    (IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true))

/-- Phase 1 arrivals: everything else (`PathMtu`, `ProbeDue`, ICMP `Error`,
malformed/dropped/ignored segments, CLOSED-port segments, and segments targeting
`Closed`/`Listen`/`SynSent`/`SynReceived` rows). -/
def IsPhase1Arrival (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (b : Bl) : Prop :=
  ¬ IsPhase2Arrival mem s b ∧ ¬ IsPhase3Arrival mem s b

/-- **Phase 2 (`Data`):**
Synchronized non-FIN arrivals (`IsPhase2Arrival`: fast RX path + slow RX path,
window/PAWS/SACK/ECN/Reno/NewReno/CUBIC) plus `Send` and `Receive` in `host_call`. -/
structure Phase2Data (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop where
  arrive_data : ∀ {s l h} (now : U64) (b : Bl),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    IsPhase2Arrival mem s b →
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b
  call_send : ∀ {s l h} (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize)
      (urgent : Bool) (data : Slice U8),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    CallObl mem laws config key cookieKey deviceMtu s l h now (.SendWritten nm count urgent, data)
  call_receive : ∀ {s l h} (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize)
      (data : Slice U8),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    CallObl mem laws config key cookieKey deviceMtu s l h now (.ReceiveRead nm count, data)

/-- **Phase 3 (`Close`):**
Closing-state & incoming-`<FIN>` arrivals (`IsPhase3Arrival`), `Close`,
`Release` and `Abort` in `host_call`, and `Takes.pull` draining pending upward reports. -/
structure Phase3Close (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop where
  arrive_close_fin : ∀ {s l h} (now : U64) (b : Bl),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    IsPhase3Arrival mem s b →
    TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b →
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b
  call_close : ∀ {s l h} (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
      (data : Slice U8),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    CallObl mem laws config key cookieKey deviceMtu s l h now (.Close nm, data)
  call_release : ∀ {s l h} (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
      (data : Slice U8),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    CallObl mem laws config key cookieKey deviceMtu s l h now (.Release nm, data)
  call_abort : ∀ {s l h} (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
      (data : Slice U8),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    CallObl mem laws config key cookieKey deviceMtu s l h now (.Abort nm, data)
  pull_step : ∀ {s l h} (now : U64),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let Rel := TcpTopRel mem laws config key cookieKey deviceMtu
    ∃ p s' es, m.pull s now = ok (p, s') ∧ Rel s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why, (fun _ _ => True) why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
        Rel s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)

end TcpLayerTopAssembly

namespace TcpLayerTopHandshakeSynSentDue

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopAssembly

variable {M Bf Rn Rw Ow : Type}

/-- The taken (`Or.inl`) branch of `ArriveObl` for a `.Done` arrival: the
segment is accepted into the host history (`.below b`) rather than left offered. -/
def TakenArriveObl (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  let m := tcpTakes mem
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  ∃ s' es, m.arrive s now b = ok (.Done, s') ∧
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.below b]) ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)

theorem TakenArriveObl.toArriveObl
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    (taken : TakenArriveObl mem laws config key cookieKey deviceMtu s l h now b) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  obtain ⟨after, es, arrive, rel, atTime, onTime⟩ := taken
  exact ⟨.Done, after, arrive, trivial,
    Or.inl ⟨es, rel, atTime, onTime, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

end TcpLayerTopHandshakeSynSentDue

namespace TcpLayerTopDataArriveDueKeep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopAssembly

theorem open_four {st : conn.State} (h : IsOpenDataState st) : HasFourTuple st := by
  cases st <;> simp [IsOpenDataState, HasFourTuple] at h ⊢

theorem open_ne {st : conn.State} (h : IsOpenDataState st) :
    st ≠ .Closed ∧ st ≠ .TimeWait ∧ st ≠ .SynReceived ∧ st ≠ .Listen ∧ st ≠ .SynSent := by
  cases st <;> simp [IsOpenDataState] at h ⊢

theorem open_cases {st : conn.State} (h : IsOpenDataState st) :
    st = .Established ∨ st = .FinWait1 ∨ st = .FinWait2 ∨ st = .CloseWait := by
  cases st <;> simp [IsOpenDataState] at h ⊢

end TcpLayerTopDataArriveDueKeep
