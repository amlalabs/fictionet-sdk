import TcpLayer.Top.Calls.WrittenOut

/-! # The calls of the TCP layer that are proven to meet RFC 9293, and those that are not

`tcp_meets_rfc` is the release theorem of the TCP layer, over the form the running stack's proof
reads. A host the constructor gives (`Tcp::new`, `Tcp::set_cookie_key` when there is a key,
`Tcp::set_device_mtu`) starts with the empty log, and in every state a call leaves it in, each call
of the layer's two traits and of its API (RFC 9293 3.9.1's calls, the settlement of a closed place,
the pull of the reports TCP owes) is taken by events RFC 9293 allows. It does not bound the other
timers from above: no timer but the delayed ACK has a last moment in the form, so a host that never
sends again after a loss meets it too.

It does not cover, and says nothing of:

* the answer of `Tcp::settle` and `Tcp::refit`: only that they return and leave a host the theorem still holds of;
  a settlement that always answers `true` and clears nothing, or always `false`, meets it too. After a refit
  answered `true` the connections opened on the place have the memory that came with it. The relation is one for all
  functions `memoryOf` from a size to memory, so each call may bring memory of its own;
* when the constructor gives a host: one that always answers `None` meets it too.
  `startTcp_some_iff` (`Top/Calls/New.lean`) says when: exactly when the configuration and the
  arenas fit;
* `Tcp::set_device_mtu` after the start: the device MTU is fixed when the host starts;
* the calls by row place: `stream::close_at`, `abort_at`, `write_send_at`, `read_recv_at`. The stack
  closes and aborts by these; CLOSE and ABORT here are the calls by name;
* why a call by name is refused, but for a RECEIVE answered "connection does not exist"; how many of
  the octets at hand a RECEIVE gives; and what STATUS answers;
* a SEND whose room is asked for in one call and whose octets are sent in a later one, as the stack
  does it: here asking, writing and sending are one step;
* the reads of a row: `stream::status`, `row_state`, `row_unread`, `row_ready`, `row_may_send`,
  `row_may_recv`, `row_can_send`, `row_syn_acknowledged`, `read_refusal`; and `stream::readable` and `stream::send_room`
  when no RECEIVE or SEND follows them in the same step;
* `Layer::failed_v6`, `Layer::waiting_for_v6`, `Learns::learned`, `Tcp::idle_wake`,
  `Tcp::waits_below`, `Tcp::in_use`, `Tcp::memory` and `user::ephemeral_port`.

`tcp_meets_rfc_named` is the same statement in the names the proofs use. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

/-- `tcp_meets_rfc` in the names the proofs use (`written_out_iff`). -/
theorem tcp_meets_rfc_named {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (counts : Counts mem) :
    ∃ Rel : TcpInit M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop,
      Starts (startTcp mem) Rel ∧
      ∀ memoryOf c, MeetsRfc (tcpTakes mem) (tcpHostApiWithSettleOn mem memoryOf c.deviceMtu.val)
        (tcpForm (c.host mem) c.key c.cookieKey c.deviceMtu.val) tcpReadingWithSettle
        TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (Rel c)
        (arrivalEvidence := some (tcpArrivalEvidence c.deviceMtu.val)) :=
  ⟨fun c => TcpRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val, tcp_starts mem laws counts,
    fun _ _ => tcp_meets_open_resolution_with_settle⟩

/-- **What TCP does in its two traits, in the host calls of RFC 9293 3.9.1 and in its reports is
allowed by RFC 9293**, on any lawful storage, heap or fixed, that answers when it is asked for a
larger table of sent packets, with one or without (`more`), and whose row table can say how many
places it has (`counts`, which is `Counts mem`: `Tcp::new` counts the rows it is given; arrays,
slices, borrowed slices and vectors can, `Top/Calls/Fits.lean`). It does not cover the answer of
`Tcp::settle` and `Tcp::refit`, a device MTU changed after the start, CLOSE and ABORT as the stack makes them, nor
the other calls, reads and answers listed at the head of this file. The input is the configuration,
the arenas, the ISN key, the cookie key if any, and the device's IP MTU: 0 (none yet) or 68 to 65535. -/
theorem tcp_meets_rfc {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (buf : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (runs : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (owed : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (more : ∀ table size, ∃ answer table', mem.more_sent table size = ok (answer, table') ∧
      Machines.Storage.RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst table' table)
    (counts : ∀ t, ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok n) :
    ∃ Rel : _ → Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop,
      Starts (S := Tcp M Bf Rn Rw Ow) (fun (c : memory.Config × memory.Arenas M Bf Rn Rw Ow ×
          Std.Array U8 32#usize × Option (Std.Array U8 32#usize) ×
          { m : U32 // m = 0#u32 ∨ (68 ≤ m.val ∧ m.val ≤ 65535) }) => do
        let (config, arenas, key, cookieKey, deviceMtu) := c
        let made ← Tcp.new mem config arenas key
        match made with
        | none => ok none
        | some made =>
          let keyed ← match cookieKey with
            | none => ok made
            | some k => Tcp.set_cookie_key mem made { seed := k }
          let placed ← Tcp.set_device_mtu mem keyed deviceMtu.val
          ok (some placed)) Rel ∧
      ∀ (memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)) config arenas key cookieKey deviceMtu, MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple
          mem)
        { call := fun s now q =>
            match q with
            | .inl q₀ => do
                let (a, s') ← inPlaceCall mem s now q₀
                ok (.inl a, s')
            | .inr (.inl (at_, sizes)) => do
                let (did, s') ← match sizes with
                  | none => Tcp.settle mem s at_
                  | some sizes => match memoryOf sizes with
                    | none => Tcp.settle mem s at_
                    | some replacement => Tcp.refit mem s at_ replacement
                ok (.inr (.inl did), s')
            | .inr (.inr ()) => do
                let (report, s') ←
                  (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple
                    mem).pull s now
                ok (.inr (.inr report), s')
          admits := fun _ q =>
            match q with
            | .inl q₀ => tcpAdmits deviceMtu.val q₀
            | .inr (.inl (_, sizes)) => match sizes with
              | none => True
              | some sizes => ∃ replacement, memoryOf sizes = some replacement ∧
                  MemoryHas mem replacement.receive replacement.send replacement.early replacement.scoreboard sizes
            | .inr (.inr ()) => True }
        (formWithSettle fun l =>
          let sizes := (tcpHostConfig mem config arenas.rows).after l
          formWithResolution fictionet_interface_datagrams.IcmpMessage
            (tcpNamedConfigOf sizes.receive_bytes deviceMtu.val) key 0 tcpEndpointConfig sizes.runs
            (cookieKey.map TcpLayerCookieTag.keyTag) (SettledBefore l))
        tcpReadingWithSettle TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True)
        (Rel (config, arenas, key, cookieKey, deviceMtu))
        (arrivalEvidence := some (tcpArrivalEvidence deviceMtu.val)) :=
  (written_out_iff mem (tcpTakes mem) (tcpHostApiWithSettleOn mem)).mp
    (tcp_meets_rfc_named mem ⟨buf, runs, rows, owed, more⟩ counts)

end TcpTop
