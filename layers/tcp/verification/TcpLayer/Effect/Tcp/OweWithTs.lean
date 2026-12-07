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
      let (places, as_mut_back) ←
        memoryMemoryInst.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut self.owed
      let size := Slice.len places
      if self.owed_len >= size
      then let t := as_mut_back places
           ok { self with owed := t }
      else
        match reply with
        | arrive.Reply.None =>
          let t := as_mut_back places
          ok { self with owed := t }
        | arrive.Reply.Reset seq =>
          let «at» ← self.owed_start + self.owed_len
          let at1 ← if «at» >= size
                      then «at» - size
                      else ok «at»
          let places1 ←
            Slice.update places at1
              ({
                 ends,
                 seq,
                 ack := 0#u32,
                 flags := arrive.RST,
                 tos,
                 hop_limit,
                 ts_present,
                 ts_val,
                 ts_ecr
               } : Owed)
          let i ← self.owed_len + 1#usize
          let t := as_mut_back places1
          ok { self with owed := t, owed_len := i }
        | arrive.Reply.ResetAck ack =>
          let i ← lift (arrive.RST ||| arrive.ACK)
          let «at» ← self.owed_start + self.owed_len
          let at1 ← if «at» >= size
                      then «at» - size
                      else ok «at»
          let places1 ←
            Slice.update places at1
              ({
                 ends,
                 seq := 0#u32,
                 ack,
                 flags := i,
                 tos,
                 hop_limit,
                 ts_present,
                 ts_val,
                 ts_ecr
               } : Owed)
          let i1 ← self.owed_len + 1#usize
          let t := as_mut_back places1
          ok { self with owed := t, owed_len := i1 }
      ) : Result (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)) := rfl

end TcpEffect
