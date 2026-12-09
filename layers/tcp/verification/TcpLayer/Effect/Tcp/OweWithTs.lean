import FictionetLayerTcp.Groups.Tcp_owe_with_ts

/-! # `Tcp::owe_with_ts`, the one place proofs read it

Queues a reset for `ends` with per-connection `tos`, `hop_limit`, and
optional RFC 7323 Timestamps option, unless the queue is full.

`Tcp.owe_with_ts_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.Tcp.owe_with_ts`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::owe_with_ts` as the translation writes it. -/
theorem Tcp.owe_with_ts_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (ends : conn.Ends) (reply : arrive.Reply) (tos : Std.U8) (hop_limit : Option Std.U8) (ts_present : Bool) (ts_val : Std.U32) (ts_ecr : Std.U32) :
    fictionet_layer_tcp.Tcp.owe_with_ts memoryMemoryInst self ends reply tos hop_limit ts_present ts_val ts_ecr =
      ((do
      match reply with
      | arrive.Reply.None => ok self
      | arrive.Reply.Reset seq =>
        let (_, self1) ←
          Tcp.queue_owed memoryMemoryInst self
            {
              ends,
              seq,
              ack := 0#u32,
              flags := arrive.RST,
              syn_mss := 0#u16,
              tos,
              hop_limit,
              ts_present,
              ts_val,
              ts_ecr
            }
        ok self1
      | arrive.Reply.ResetAck ack =>
        let i ← lift (arrive.RST ||| arrive.ACK)
        let (_, self1) ←
          Tcp.queue_owed memoryMemoryInst self
            {
              ends,
              seq := 0#u32,
              ack,
              flags := i,
              syn_mss := 0#u16,
              tos,
              hop_limit,
              ts_present,
              ts_val,
              ts_ecr
            }
        ok self1
      ) : Result (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)) := rfl

end TcpEffect
