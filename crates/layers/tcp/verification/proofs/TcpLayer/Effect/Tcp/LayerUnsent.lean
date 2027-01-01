import TcpLayer.Effect.Tcp.PreparedIsRow
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_unsent

/-! # `Tcp::unsent`, the one place proofs read it

`Tcp.layer_unsent_eq` states the call. The host can get a route or the source
address at any time, so a row's segment refused for want of one is put off, as
one the layer below answers "later" for. The chosen row's table of sent packets
grows after, as in `emit`. It is the only proof that unfolds
`fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type _} (mem : memory.Memory M Bf Rn Rw Ow)

/-- What `Tcp::unsent` does by the refusal, before a table grows. -/
def Tcp.refusedChosen (s : Tcp M Bf Rn Rw Ow) (now : U64) (why : fictionet_interface_datagrams.SendRefusal) :
    Result (Tcp M Bf Rn Rw Ow) :=
  match why with
  | .TooLarge limit => Tcp.too_large_chosen mem s now (.Segment limit)
  | .Arguments | .NoRoute =>
    match s.prepared with
    | .Row _ => Tcp.deferred_chosen mem s now
    | .Nothing | .Reset => Tcp.unsent_chosen mem s now
  | .LocalNetwork => Tcp.unsent_chosen mem s now
  | .AddressUnreachable6 => (do
    let (rows, prepared, reports) ←
      match s.prepared with
      | .Nothing => ok (s.rows, Prepared.Nothing, s.reports_owed)
      | .Reset => ok (s.rows, Prepared.Reset, s.reports_owed)
      | .Row row => do
        let (slot, put) ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows row
        let (rows, reports) ←
          match slot with
          | none => ok (put none, s.reports_owed)
          | some conn => do
            let conn ← icmp.Conn.resolution_failed_v6
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst conn
            ok (put (some conn), s.reports_owed || conn.reports.pending)
        ok (rows, s.prepared, reports)
    Tcp.unsent_chosen mem { s with rows, prepared, reports_owed := reports } now)

/-- `Tcp::unsent`: the step by the refusal, then the growth. -/
theorem Tcp.layer_unsent_eq (s : Tcp M Bf Rn Rw Ow) (now : U64) (why : fictionet_interface_datagrams.SendRefusal) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent mem s now why =
      (do
        let refused ← Tcp.refusedChosen mem s now why
        Tcp.grow_sent mem refused s.prepared) := by
  cases why with
  | Arguments | NoRoute =>
    obtain ⟨isRow, read, iff⟩ := Tcp.prepared_is_row_spec mem s
    unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent Tcp.refusedChosen
    simp only [read, bind_ok]
    cases chosen : s.prepared <;> simp_all
  | _ => rfl

end TcpEffect
