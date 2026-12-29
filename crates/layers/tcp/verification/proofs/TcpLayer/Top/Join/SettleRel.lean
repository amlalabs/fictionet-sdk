import TcpLayer.Top.Join.SettleSpec

/-! # The TCP host with settlement, and its relation

`tcpHostApiWithSettleOn` is the host's API with the settlement of a row and the addressed pull
of a report. `OpenResolutionRelWithSettle` relates the host to a log of it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- The TCP host API on a device of IP MTU `deviceMtu`, with closed-row
settlement and addressed report pulls. -/
abbrev tcpHostApiWithSettleOn (mem : memory.Memory M Bf Rn Rw Ow) (deviceMtu : U32) :
    Api (Tcp M Bf Rn Rw Ow) TcpSettleCall TcpSettleAnswer :=
  { call := fun s now q =>
      match q with
      | .inl q₀ => do
          let (a, s') ← inPlaceCall mem s now q₀
          ok (.inl a, s')
      | .inr (.inl at_) => do
          let (did, s') ← Tcp.settle mem s at_
          ok (.inr (.inl did), s')
      | .inr (.inr ()) => do
          let (report, s') ← (tcpTakes mem).pull s now
          ok (.inr (.inr report), s')
    admits := fun _ q =>
      match q with
      | .inl q₀ => tcpAdmits deviceMtu q₀
      | .inr _ => True }

/-- The open TCP relation extended with in-place slot settlement: the extended
log and boundary history satisfy `Kept` for `openResolutionFormWithSettle`, and
the projected base log is related to the native TCP state by
`OpenResolutionRelOf`, with the names that the settlements of the log gave up
(`SettledBefore`). -/
def OpenResolutionRelWithSettle (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) (s : Tcp M Bf Rn Rw Ow) (log : List TcpSettleEv)
    (h : List LayerEvSettle) : Prop :=
  Kept (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle log h ∧
    ∃ hBase, OpenResolutionRelOf mem laws config key cookieKey deviceMtu (SettledBefore log) s
      (project log) hBase

/-- A step of the base log is a step of the log with settlements. -/
theorem step_base
    {s s' : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {es : List (CallsEv Msg)}
    {h : List LayerEvSettle} {hBase xs : List LayerEv}
    (before : Kept (openResolutionFormWithSettle config deviceMtu key cookieKey)
      tcpReadingWithSettle log h)
    (baseBefore : OpenResolutionRelOf mem laws config key cookieKey deviceMtu (SettledBefore log) s (project log) hBase)
    (baseAfter : OpenResolutionRelOf mem laws config key cookieKey deviceMtu (SettledBefore log) s'
      (project log ++ es) (hBase ++ xs)) :
    OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s'
      (log ++ es.map TcpSettleEv.base) (h ++ xs.map liftEv) := by
  refine ⟨kept_append_base before (open_resolution_kept baseBefore) (open_resolution_kept baseAfter),
    hBase ++ xs, ?_⟩
  simpa only [project_append, project_map_base, settledBefore_append_base] using baseAfter

end TcpLayerTopJoin
