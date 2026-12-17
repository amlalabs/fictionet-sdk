import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleAfterEcho
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoOptionsTable

/-! # The two handles after the echo, and what its third poll leaves

The options calls at the start of the echo change only the settings of the two entries, so the names
the handshake made hold after it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

section

variable {before : Net.Sockets} {server client : sockets.TcpHandle} {serverRow clientFirst clientRow : LoopbackTcpRow}
  {spare : Option (LoopbackTcpRow × sockets.TcpEntry)} {serverEntry clientEntry oldServer oldClient : sockets.TcpEntry}

/-- The table after the options calls for both handles, with the entries the calls found. -/
abbrev optionsSet (before : Net.Sockets) (serverRow clientFirst clientRow : LoopbackTcpRow)
    (spare : Option LoopbackTcpRow) (serverEntry clientEntry : sockets.TcpEntry) : Net.TcpTable :=
  loopbackEchoOptionsWritebackOf (loopbackEchoOptionsWritebackOf before.tcp 0#usize serverEntry serverRow clientFirst spare)
    1#usize clientEntry serverRow clientRow spare

/-- Two accounts of the same options calls name the same entries. -/
private theorem options_entries (inside : 1 < before.tcp.entries.slice.val.length)
    (one : sockets.tcp.TcpSockets.set_options Net.tcp before.tcp server loopbackEchoTcpOptions = ok (.Ok (),
      loopbackEchoOptionsWritebackOf before.tcp 0#usize serverEntry serverRow clientFirst (spare.map Prod.fst)))
    (two_ : sockets.tcp.TcpSockets.set_options Net.tcp
      (loopbackEchoOptionsWritebackOf before.tcp 0#usize serverEntry serverRow clientFirst (spare.map Prod.fst))
      client loopbackEchoTcpOptions =
        ok (.Ok (), optionsSet before serverRow clientFirst clientRow (spare.map Prod.fst) serverEntry clientEntry))
    (oneOld : sockets.tcp.TcpSockets.set_options Net.tcp before.tcp server loopbackEchoTcpOptions = ok (.Ok (),
      loopbackEchoOptionsWritebackOf before.tcp 0#usize oldServer serverRow clientFirst (spare.map Prod.fst)))
    (twoOld : sockets.tcp.TcpSockets.set_options Net.tcp
      (loopbackEchoOptionsWritebackOf before.tcp 0#usize oldServer serverRow clientFirst (spare.map Prod.fst))
      client loopbackEchoTcpOptions =
        ok (.Ok (), optionsSet before serverRow clientFirst clientRow (spare.map Prod.fst) oldServer oldClient)) :
    ({ serverEntry with settings := sockets.tcp.Settings.OPENED } : sockets.TcpEntry) =
        { oldServer with settings := sockets.tcp.Settings.OPENED } ∧
      ({ clientEntry with settings := sockets.tcp.Settings.OPENED } : sockets.TcpEntry) =
        { oldClient with settings := sockets.tcp.Settings.OPENED } := by
  have first := (Library.ok_pair_inj (one.symm.trans oneOld)).2
  unfold optionsSet at two_
  rw [first] at two_
  have second := (Library.ok_pair_inj (two_.symm.trans twoOld)).2
  have written (table : Slice sockets.TcpEntry) (slot : Usize) (entry : sockets.TcpEntry) (there : slot.val < table.val.length) :
      (table.set_opt slot (some entry)).val[slot.val]? = some entry := by
    rw [Slice.set_opt_val_eq, list_set_opt_some, List.getElem?_set_self there]
  constructor
  · have tables := congrArg (fun t : Net.TcpTable => t.entries.slice.val[(0#usize : Usize).val]?) first
    have new := written before.tcp.entries.slice 0#usize { serverEntry with settings := sockets.tcp.Settings.OPENED }
      (by change 0 < _; omega)
    have old := written before.tcp.entries.slice 0#usize { oldServer with settings := sockets.tcp.Settings.OPENED }
      (by change 0 < _; omega)
    exact Option.some.inj (new.symm.trans (Eq.trans tables old))
  · have there : (1#usize : Usize).val < (loopbackEchoOptionsWritebackOf before.tcp 0#usize oldServer serverRow
        clientFirst (spare.map Prod.fst)).entries.slice.val.length := by
      change 1 < (before.tcp.entries.slice.set_opt 0#usize _).val.length
      rw [Slice.set_opt_val_eq, list_set_opt_some, List.length_set]
      exact inside
    have tables := congrArg (fun t : Net.TcpTable => t.entries.slice.val[(1#usize : Usize).val]?) second
    have new := written _ 1#usize { clientEntry with settings := sockets.tcp.Settings.OPENED } there
    have old := written _ 1#usize { oldClient with settings := sockets.tcp.Settings.OPENED } there
    exact Option.some.inj (new.symm.trans (Eq.trans tables old))

/-- The names after the echo, from the entries before the options calls. -/
theorem NamedBetween.of_options {after : Net.Sockets}
    (table : before.tcp.entries.slice.val = loopbackEntriesList oldServer oldClient (spare.map Prod.snd))
    (serverId : LoopbackTcpEntryIdentity before server 0#u32 1#u64 oldServer)
    (clientId : LoopbackTcpEntryIdentity before client 1#u32 2#u64 oldClient)
    (one : sockets.tcp.TcpSockets.set_options Net.tcp before.tcp server loopbackEchoTcpOptions = ok (.Ok (),
      loopbackEchoOptionsWritebackOf before.tcp 0#usize serverEntry serverRow clientFirst (spare.map Prod.fst)))
    (two_ : sockets.tcp.TcpSockets.set_options Net.tcp
      (loopbackEchoOptionsWritebackOf before.tcp 0#usize serverEntry serverRow clientFirst (spare.map Prod.fst))
      client loopbackEchoTcpOptions =
        ok (.Ok (), optionsSet before serverRow clientFirst clientRow (spare.map Prod.fst) serverEntry clientEntry))
    (oneOld : sockets.tcp.TcpSockets.set_options Net.tcp before.tcp server loopbackEchoTcpOptions = ok (.Ok (),
      loopbackEchoOptionsWritebackOf before.tcp 0#usize oldServer serverRow clientFirst (spare.map Prod.fst)))
    (twoOld : sockets.tcp.TcpSockets.set_options Net.tcp
      (loopbackEchoOptionsWritebackOf before.tcp 0#usize oldServer serverRow clientFirst (spare.map Prod.fst))
      client loopbackEchoTcpOptions =
        ok (.Ok (), optionsSet before serverRow clientFirst clientRow (spare.map Prod.fst) oldServer oldClient))
    (entries : after.tcp.entries =
      (optionsSet before serverRow clientFirst clientRow (spare.map Prod.fst) serverEntry clientEntry).entries)
    (set : after.tcp.set = before.tcp.set) (count : after.tcp.count.val = 2 + spare.toList.length)
    (serverMinted : server.tag ≠ 0#u64) (clientMinted : client.tag ≠ 0#u64)
    (spareQuiet : ∀ row entry, spare = some (row, entry) → row.incarnation.state = .Listen ∧ row.owes = false ∧
      0#u64 < row.incarnation.timers.wake ∧ row.reports.pending = false ∧ entry.state = .Named) :
    NamedBetween server client spare after { oldServer with settings := sockets.tcp.Settings.OPENED }
      { oldClient with settings := sockets.tcp.Settings.OPENED } 1#u64 2#u64 := by
  have inside : 1 < before.tcp.entries.slice.val.length := by
    rw [table]
    cases spare <;> simp [loopbackEntriesList]
  obtain ⟨sameServer, sameClient⟩ := options_entries inside one two_ oneOld twoOld
  have reached := (loopback_echo_options_pair_table before server client serverRow clientFirst clientRow (spare.map Prod.fst)
    serverEntry clientEntry oldServer oldClient (spare.map Prod.snd) table serverId clientId one two_).1
  exact {
    entries := by
      refine (congrArg (fun es : alloc.vec.Vec sockets.TcpEntry => es.val) entries).trans (Eq.trans reached ?_)
      rw [sameServer, sameClient]
    count, serverSlot := serverId.row, serverMinted, serverNamed := serverId.named, serverTag := serverId.tag
    serverOpened := serverId.opened, serverFits := serverId.generationLt
    serverMint := by rw [set]; exact serverId.tagOf
    clientSlot := clientId.row, clientMinted, clientNamed := clientId.named, clientTag := clientId.tag
    clientOpened := clientId.opened, spareQuiet }

end

/-- The server's reply leaves its retransmission timer set. -/
theorem reply_armed {ifc : Net.Iface} {ss : Net.Sockets} {packet : Slice U8} {hostRx : AppVecTcpHost}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {serverPort clientPort : U16}
    {serverSeq clientSeq : U64}
    (third : LoopbackTcpEchoThirdPoll ifc ss packet hostRx server client extra serverPort clientPort serverSeq clientSeq)
    (hold : third.sent.incarnation.ecn.timer_hold = false) (cap : third.sent.incarnation.rtt.rto.val ≤ 60000) :
    third.sent.incarnation.timers.retransmit ≠ seq.FAR := by
  rw [third.sentRetransmit, ← third.sentPreserved.timerHold, hold]
  intro equal
  have value := congrArg UScalar.val equal
  change (TcpEffect.rtoMs server).val = seq.FAR.val at value
  rw [TcpEffect.rtoMs_val, seq.FAR_val] at value
  rw [third.sentPreserved.rtt] at cap
  have least := Nat.min_le_left server.incarnation.rtt.rto.val seq.FAR.val
  rw [seq.FAR_val] at least
  omega

#print axioms NamedBetween.of_options
#print axioms reply_armed

end StackGlue.Poll.TcpLoopback
