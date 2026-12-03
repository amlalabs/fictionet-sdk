import TcpLayerTopStart

/-! # Frozen 4-phase interfaces and top assembly (`tcp_meets_rfc_of_phases`)

Defines the four disjoint, zero-overlap phase interfaces for the 4-way AGY/Claude
parallel sprint, and proves `tcp_meets_rfc_of_phases` directly on the foundations:

* **`Phase1Handshake`** (AGY Worker 1 — `TcpLayerTopHandshake.lean`):
  `arrive` on non-synchronized/control/unmatched/handshake arrivals, plus
  `host_call` on `OpenActive`, `OpenPassive`, `Status`, `Set`.
* **`Phase2Data`** (AGY Worker 2 — `TcpLayerTopData.lean`):
  `arrive` on non-FIN synchronized data/ACK/window/PAWS/SACK/ECN arrivals, plus
  `host_call` on `Send`, `Receive`.
* **`Phase3Close`** (Claude Worker 1 — `TcpLayerTopClose.lean`):
  `arrive` on closing states (`Closing`, `LastAck`, `TimeWait`) and incoming
  `<FIN>` segments, `host_call` on `Close`, `Abort`, and `Takes.pull` draining
  asynchronous upward reports (`CloseReport`, `Urgent`, `Icmp`, `R1`).
* **`Phase4Timers`** (Claude Worker 2 — `TcpLayerTopTimers.lean`):
  `Layer.prepare` (including `emit`, `unsent`, `deferred`, and quiet `none`
  with `CleanAt` / `Due` / `Finished`), `Layer.unblocked`, `Layer.wake`
  (`HostWakeEq` + `Recoverable`), and `MeetsRfc.progress` (`rank`, `burst`).

When Phases 1–4 land, the final `tcp_meets_rfc` theorem in `TcpLayerTop.lean` is
literally a 1-line call to `tcp_meets_rfc_of_phases` whose statement matches
`#stack_shape` Checks B1/B2/B3 and C1–C4 verbatim!
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopStart

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAssembly

/-! ## Disjoint arrival partition across Phases 1, 2, and 3 -/

/-- The `arrive` obligation of `MeetsRfc` at one specific `(s, l, h, now, b)`. -/
def ArriveObl {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow Ls) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (b : Bl) : Prop :=
  let m := tcpTakes mem
  let r := tcpHostForm config.receive_bytes key
  let Rel := TcpTopRel mem laws config key
  ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands tcpBack b a ∧
    ((∃ es, Rel s' (l ++ es) (h ++ .below b :: answer a) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      (a = .Held → HeldThen m r (fun _ _ => True) Rel s' (l ++ es) (h ++ [.below b]) now) ∧
      ∀ x, a = .Up x → ∀ why, (fun _ _ => True) why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
        Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
     (a = .Done ∧ OwesPrepare m s now ∧ r.controlOnly l (tcpReading.below (downs h) (.record b)) ∧
      ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))

/-- The `call` obligation of `MeetsRfc` at one specific `(s, l, h, now, q)`. -/
def CallObl {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow Ls) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (q : HostQ) : Prop :=
  let api := tcpHostApi mem
  let r := tcpHostForm config.receive_bytes key
  let Rel := TcpTopRel mem laws config key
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
holding `row`, with header `FIN` bit `hasFin`. `Tcp.find_for` returns the host it
leaves (it rebuilds the flow index when the connection was missing from its
chain); `row` is the slot's row in that host, the one the arrival reads. -/
def TargetsRow {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (s : Tcp M Bf Rn Rw Ow Ls) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool) : Prop :=
  ∃ proto dg src dst net bytes decoded sy host,
    b = .Upward (.Transport proto dg) ∧
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
    network_of src dst = ok (some net) ∧
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
    syns_of dg = ok sy ∧
    syn_ignored decoded.fields.flags sy net = ok false ∧
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some i, host) ∧
    SlotSome mem host i row ∧
    hasFin = ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)

/-- Phase 2 arrivals: decoded, non-ignored `Transport` segments targeting a row
in `Established`/`FinWait1`/`FinWait2`/`CloseWait` with `FIN = false`. -/
def IsPhase2Arrival {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (s : Tcp M Bf Rn Rw Ow Ls) (b : Bl) : Prop :=
  ∃ i row, TargetsRow mem s b i row false ∧ IsOpenDataState row.state

/-- Phase 3 arrivals: decoded, non-ignored `Transport` segments targeting a row
in `Closing`/`LastAck`/`TimeWait`, OR targeting an open data row with `FIN = true`. -/
def IsPhase3Arrival {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (s : Tcp M Bf Rn Rw Ow Ls) (b : Bl) : Prop :=
  ∃ i row hasFin, TargetsRow mem s b i row hasFin ∧
    (IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true))

/-- Phase 1 arrivals: everything else (`PathMtu`, `ProbeDue`, ICMP `Error`,
malformed/dropped/ignored segments, CLOSED-port segments, and segments targeting
`Closed`/`Listen`/`SynSent`/`SynReceived` rows). -/
def IsPhase1Arrival {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (s : Tcp M Bf Rn Rw Ow Ls) (b : Bl) : Prop :=
  ¬ IsPhase2Arrival mem s b ∧ ¬ IsPhase3Arrival mem s b

/-! ## The 4 frozen phase interfaces -/

/-- **Phase 1 (`Handshake` — AGY Worker 1):**
Non-data/handshake/control/unmatched arrivals (`IsPhase1Arrival`) plus
`OpenActive`, `OpenPassive`, `Status`, and `Set` in `host_call`. -/
structure Phase1Handshake {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) : Prop where
  arrive_handshake : ∀ {s l h} (now : U64) (b : Bl),
    TcpTopRel mem laws config key s l h →
    IsPhase1Arrival mem s b →
    ArriveObl mem laws config key s l h now b
  call_open_active : ∀ {s l h} (now : U64) (row : Usize)
      (la : fictionet_core.addresses.Address) (lp : U16)
      (ra : fictionet_core.addresses.Address) (rp : U16) (data out : Slice U8),
    TcpTopRel mem laws config key s l h →
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data, out)
  call_open_passive : ∀ {s l h} (now : U64) (row : Usize) (lp : U16)
      (bound : fictionet_interface_streams.tcp.TcpBound) (data out : Slice U8),
    TcpTopRel mem laws config key s l h →
    CallObl mem laws config key s l h now (.OpenPassive row lp bound, data, out)
  call_status : ∀ {s l h} (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
      (data out : Slice U8),
    TcpTopRel mem laws config key s l h →
    CallObl mem laws config key s l h now (.Status nm, data, out)
  call_set : ∀ {s l h} (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
      (setting : fictionet_interface_streams.tcp.TcpSetting) (data out : Slice U8),
    TcpTopRel mem laws config key s l h →
    CallObl mem laws config key s l h now (.Set nm setting, data, out)

/-- **Phase 2 (`Data` — AGY Worker 2):**
Synchronized non-FIN arrivals (`IsPhase2Arrival`: fast RX path + slow RX path,
window/PAWS/SACK/ECN/Reno/NewReno/CUBIC) plus `Send` and `Receive` in `host_call`. -/
structure Phase2Data {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) : Prop where
  arrive_data : ∀ {s l h} (now : U64) (b : Bl),
    TcpTopRel mem laws config key s l h →
    IsPhase2Arrival mem s b →
    ArriveObl mem laws config key s l h now b
  call_send : ∀ {s l h} (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
      (urgent : Bool) (data out : Slice U8),
    TcpTopRel mem laws config key s l h →
    CallObl mem laws config key s l h now (.Send nm urgent, data, out)
  call_receive : ∀ {s l h} (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
      (data out : Slice U8),
    TcpTopRel mem laws config key s l h →
    CallObl mem laws config key s l h now (.Receive nm, data, out)

/-- **Phase 3 (`Close` — Claude Worker 1):**
Closing-state & incoming-`<FIN>` arrivals (`IsPhase3Arrival`), `Close` and
`Abort` in `host_call`, and `Takes.pull` draining pending upward reports. -/
structure Phase3Close {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) : Prop where
  arrive_close_fin : ∀ {s l h} (now : U64) (b : Bl),
    TcpTopRel mem laws config key s l h →
    IsPhase3Arrival mem s b →
    ArriveObl mem laws config key s l h now b
  call_close : ∀ {s l h} (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
      (data out : Slice U8),
    TcpTopRel mem laws config key s l h →
    CallObl mem laws config key s l h now (.Close nm, data, out)
  call_abort : ∀ {s l h} (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
      (data out : Slice U8),
    TcpTopRel mem laws config key s l h →
    CallObl mem laws config key s l h now (.Abort nm, data, out)
  pull_step : ∀ {s l h} (now : U64),
    TcpTopRel mem laws config key s l h →
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopRel mem laws config key
    ∃ p s' es, m.pull s now = ok (p, s') ∧ Rel s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why, (fun _ _ => True) why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
        Rel s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)

/-- **Phase 4 (`Timers` — Claude Worker 2):**
`Layer.prepare` (`emit`, `unsent`, `deferred`, and quiet `none` with `CleanAt`,
`Due`, and `Finished`), `Layer.unblocked`, `Layer.wake` (`HostWakeEq` +
`Recoverable`), and `MeetsRfc.progress` (`rank`, `burst`). -/
structure Phase4Timers {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) : Prop where
  prepare_step : ∀ {s l h} (now : U64),
    TcpTopRel mem laws config key s l h →
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopRel mem laws config key
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧ True ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          Rel s'' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es)))
  unblocked_step : ∀ {s l h},
    TcpTopRel mem laws config key s l h →
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧
      TcpTopRel mem laws config key s' l h
  wake_step : ∀ {s l h},
    TcpTopRel mem laws config key s l h →
    let r := tcpHostForm config.receive_bytes key
    ∃ w : U64, (tcpTakes mem).LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t)
  progress_step :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopRel mem laws config key
    ∃ (rank burst : Tcp M Bf Rn Rw Ow Ls → Nat),
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.LayerInst.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
        m.pull s' now = ok (.Nothing, s'') →
        m.LayerInst.wake s' = ok w → w.val ≠ U64.max → r.clock l now < U64.max / 2 →
        r.clock l now < w.val ∧
          ∃ o'' s3, m.LayerInst.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, m.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, m.LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                m.pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        m.LayerInst.unsent s' now f = ok s'' →
        burst s'' < burst s)

/-! ## Top assembly theorem (`tcp_meets_rfc_of_phases`) -/

/-- Given the 4 phase witnesses (`Phase1Handshake`, `Phase2Data`, `Phase3Close`,
`Phase4Timers`), `Tcp` constructed by `Tcp.new` meets `TcpProtoSpec.HostCalls`
(`tcpHostForm`) in `Machines.Calls.MeetsRfc` with the exact `#stack_shape`
Checks B1/B2/B3 & C1–C4 target statement! -/
theorem tcp_meets_rfc_of_phases {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow Ls)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow Ls)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (p1 : Phase1Handshake mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (p2 : Phase2Data mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (p3 : Phase3Close mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (p4 : Phase4Timers mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now q => do
             let (ans, s', out') ← Tcp.host_call mem s now q.1 q.2.1 q.2.2
             ok ((ans, out'), s')
           admits := fun _ _ => True } :
          Api (Tcp M Bf Rn Rw Ow Ls)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8 × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × Slice U8))
        (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes key)
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        Rel := by
  classical
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  refine ⟨TcpTopRel mem laws config key, tcp_new_inv mem hBuf hRuns hRows hOwed config arenas key s₀ start, ?_⟩
  refine
    { kept := fun hRel => hRel.kept
      arrive := fun {s l h} now b hRel => by
        have hObl : ArriveObl mem laws config key s l h now b := by
          by_cases h2 : IsPhase2Arrival mem s b
          · exact p2.arrive_data now b hRel h2
          · by_cases h3 : IsPhase3Arrival mem s b
            · exact p3.arrive_close_fin now b hRel h3
            · exact p1.arrive_handshake now b hRel ⟨h2, h3⟩
        obtain ⟨a, s', ha, hh, hdisj⟩ := hObl
        rcases hdisj with ⟨es, hr, hat, hon, hhe, hrf⟩ | h2
        · exact ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hr, hat, hon, hhe, hrf⟩⟩
        · exact ⟨a, s', ha, hh, Or.inr h2⟩
      call := fun now q _ hRel => by
        rcases q with ⟨c, data, out⟩
        cases c with
        | OpenActive row la lp ra rp => exact p1.call_open_active now row la lp ra rp data out hRel
        | OpenPassive row lp bound => exact p1.call_open_passive now row lp bound data out hRel
        | Send nm urgent => exact p2.call_send now nm urgent data out hRel
        | Receive nm => exact p2.call_receive now nm data out hRel
        | Close nm => exact p3.call_close now nm data out hRel
        | Abort nm => exact p3.call_abort now nm data out hRel
        | Status nm => exact p1.call_status now nm data out hRel
        | Set nm setting => exact p1.call_set now nm setting data out hRel
      pull := fun now hRel => p3.pull_step now hRel
      header := fun rq _ => nomatch rq
      want := fun _ rq _ => nomatch rq
      prepare := fun now hRel => p4.prepare_step now hRel
      unblocked := fun hRel => p4.unblocked_step hRel
      wake := fun hRel => p4.wake_step hRel
      progress := p4.progress_step }

#print axioms tcp_meets_rfc_of_phases

end TcpLayerTopAssembly
