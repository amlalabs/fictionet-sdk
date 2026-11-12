----------------------------- MODULE Connection -----------------------------
(***************************************************************************)
(* One S7comm connection on the server side: the COTP connection, setup   *)
(* communication, the AmQ, an upload, a download the PLC pulls, and a PLC *)
(* stop arriving in the middle of any of them.                             *)
(*                                                                         *)
(* The model follows src/stdlib/protocols/s7comm.rs:                       *)
(*   - Transport::pump and Transport::offer: nothing is read while a       *)
(*     connection request waits for its answer (Phase::Offered).          *)
(*   - Server::on_event, TransportEvent::Connect: accept, stage Setup.    *)
(*   - Server::message: the AmQ check (`self.answers >= self.amq()`)      *)
(*     before a job or user data is read; acknowledgements are read      *)
(*     whatever the AmQ.                                                   *)
(*   - Server::message, Rosctr::Job: before Stage::Ready only setup       *)
(*     communication reaches Server::setup; any other job is refused     *)
(*     without the PLC hearing of it.                                      *)
(*   - Server::start_upload, upload_part, the EndUpload arm of Server::job.*)
(*   - Server::request_download, acknowledged and end_download: the next  *)
(*     download job only after the client answered the last one.         *)
(*   - Server::take_command: the transport takes queued items in order.  *)
(*                                                                         *)
(* The client is any client: it sends any message at any time, ignoring   *)
(* the AmQ, and answers the PLC's download jobs only once it has them.    *)
(* Messages are kinds, not bytes: a read stands for every job the PLC    *)
(* answers from its memory. The queue holds the kinds of what waits to go *)
(* down: answers to client jobs, jobs of the server's own and transport   *)
(* commands.                                                               *)
(*                                                                         *)
(* Each flag is the code as it is when TRUE. A control config sets one    *)
(* FALSE and names the one invariant it must violate.                     *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS
    Amq,          \* the AmQ calling settled
    MaxSent,      \* how many messages the client sends in all
    MaxInput,     \* how many it may have in flight towards the server
    CheckAmq,     \* jobs past the AmQ wait
    SetupFirst,   \* jobs before setup are refused unheard
    AwaitAck,     \* the next download job waits for the client's answer
    OneUpload     \* a second upload is refused while one runs

Kinds == {"setup", "read", "stop", "startup", "upload", "endupload",
          "reqdl", "dlpart", "dllast", "dlended"}
Jobs == {"setup", "read", "stop", "startup", "upload", "endupload", "reqdl"}
Acks == {"dlpart", "dllast", "dlended"}

VARIABLES
    cotp,        \* "listening", "offered", "open"
    stage,       \* "connecting", "setup", "ready"
    input,       \* what the client sent and the server has not read
    sent,        \* messages the client has sent
    queue,       \* what waits to go down: "answer", "job", "ctl"
    delivered,   \* server jobs the client has received and not answered
    outstanding, \* server jobs sent and not yet answered
    upload,      \* an upload runs
    uploads,     \* how many uploads have started and not ended
    download,    \* "idle", "pulling", "ending"
    mode,        \* "run", "stop"
    heardEarly   \* the PLC heard a job before setup

vars == <<cotp, stage, input, sent, queue, delivered, outstanding,
          upload, uploads, download, mode, heardEarly>>

Answers(q) == Len(SelectSeq(q, LAMBDA k: k = "answer"))

Init ==
    /\ cotp = "listening"
    /\ stage = "connecting"
    /\ input = <<>>
    /\ sent = 0
    /\ queue = <<>>
    /\ delivered = 0
    /\ outstanding = 0
    /\ upload = FALSE
    /\ uploads = 0
    /\ download = "idle"
    /\ mode = "run"
    /\ heardEarly = FALSE

\* The connection request arrives; the transport offers it up and reads
\* nothing more until it is answered.
Request ==
    /\ cotp = "listening"
    /\ cotp' = "offered"
    /\ UNCHANGED <<stage, input, sent, queue, delivered, outstanding,
                   upload, uploads, download, mode, heardEarly>>

\* The server accepts: the confirm is queued.
Accept ==
    /\ cotp = "offered" /\ stage = "connecting"
    /\ cotp' = "open"
    /\ stage' = "setup"
    /\ queue' = Append(queue, "ctl")
    /\ UNCHANGED <<input, sent, delivered, outstanding, upload, uploads,
                   download, mode, heardEarly>>

\* The client sends a job, or an answer to a download job it holds.
Send(k) ==
    /\ sent < MaxSent /\ Len(input) < MaxInput
    /\ k \in Acks => delivered > 0
    /\ input' = Append(input, k)
    /\ sent' = sent + 1
    /\ delivered' = IF k \in Acks THEN delivered - 1 ELSE delivered
    /\ UNCHANGED <<cotp, stage, queue, outstanding, upload, uploads,
                   download, mode, heardEarly>>

\* The transport takes what waits first; a server job reaches the client.
Take ==
    /\ queue /= <<>>
    /\ queue' = Tail(queue)
    /\ delivered' = IF Head(queue) = "job" THEN delivered + 1 ELSE delivered
    /\ UNCHANGED <<cotp, stage, input, sent, outstanding, upload, uploads,
                   download, mode, heardEarly>>

\* The server reads one message. Each arm is one of Server::message's.
Read ==
    LET m == Head(input) IN
    /\ cotp = "open"
    /\ input /= <<>>
    /\ (m \in Jobs /\ CheckAmq) => Answers(queue) < Amq
    /\ input' = Tail(input)
    /\ \/ /\ m \in Jobs /\ stage = "setup" /\ m /= "setup" /\ SetupFirst
          \* Refused with INVALID_SEQUENCE; the PLC hears nothing.
          /\ queue' = Append(queue, "answer")
          /\ UNCHANGED <<stage, outstanding, upload, uploads, download,
                         mode, heardEarly>>
       \/ /\ m = "setup"
          /\ stage' = IF stage = "setup" THEN "ready" ELSE stage
          \* The answer, and the limit the transport takes.
          /\ queue' = IF stage = "setup" THEN queue \o <<"answer", "ctl">>
                      ELSE Append(queue, "answer")
          /\ UNCHANGED <<outstanding, upload, uploads, download, mode,
                         heardEarly>>
       \/ /\ m \in {"read", "stop"}
          /\ stage = "ready" \/ ~SetupFirst
          /\ heardEarly' = (heardEarly \/ stage /= "ready")
          /\ mode' = IF m = "stop" THEN "stop" ELSE mode
          /\ queue' = Append(queue, "answer")
          /\ UNCHANGED <<stage, outstanding, upload, uploads, download>>
       \/ /\ m = "startup"
          /\ stage = "ready" \/ ~SetupFirst
          /\ heardEarly' = (heardEarly \/ stage /= "ready")
          /\ queue' = Append(queue, "answer")
          \* A second start is refused with NO_PARALLEL_UPLOAD.
          /\ IF upload /\ OneUpload
                THEN UNCHANGED <<upload, uploads>>
                ELSE /\ upload' = TRUE
                     /\ uploads' = uploads + 1
          /\ UNCHANGED <<stage, outstanding, download, mode>>
       \/ /\ m \in {"upload", "endupload"}
          /\ stage = "ready" \/ ~SetupFirst
          /\ heardEarly' = (heardEarly \/ stage /= "ready")
          /\ queue' = Append(queue, "answer")
          \* Without a session both are refused with INVALID_SEQUENCE.
          /\ IF m = "endupload" /\ upload
                THEN /\ upload' = FALSE
                     /\ uploads' = 0
                ELSE UNCHANGED <<upload, uploads>>
          /\ UNCHANGED <<stage, outstanding, download, mode>>
       \/ /\ m = "reqdl"
          /\ stage = "ready" \/ ~SetupFirst
          /\ heardEarly' = (heardEarly \/ stage /= "ready")
          /\ IF download = "idle"
                \* The answer and the first download job.
                THEN /\ queue' = queue \o <<"answer", "job">>
                     /\ outstanding' = outstanding + 1
                     /\ download' = "pulling"
                \* Refused with OBJECT_STATE.
                ELSE /\ queue' = Append(queue, "answer")
                     /\ UNCHANGED <<outstanding, download>>
          /\ UNCHANGED <<stage, upload, uploads, mode>>
       \/ /\ m \in {"dlpart", "dllast"}
          /\ IF download = "pulling"
                THEN /\ outstanding' = outstanding
                     /\ queue' = Append(queue, "job")
                     /\ download' = IF m = "dllast" THEN "ending" ELSE "pulling"
                ELSE UNCHANGED <<outstanding, queue, download>>
          /\ UNCHANGED <<stage, upload, uploads, mode, heardEarly>>
       \/ /\ m = "dlended"
          /\ IF download = "ending"
                THEN /\ download' = "idle"
                     /\ outstanding' = outstanding - 1
                ELSE UNCHANGED <<download, outstanding>>
          /\ UNCHANGED <<stage, queue, upload, uploads, mode, heardEarly>>
    /\ UNCHANGED <<cotp, sent, delivered>>

\* Without AwaitAck, the server sends the next download job before the
\* client answered the last one.
Eager ==
    /\ ~AwaitAck
    /\ download = "pulling"
    /\ queue' = Append(queue, "job")
    /\ outstanding' = outstanding + 1
    /\ UNCHANGED <<cotp, stage, input, sent, delivered, upload, uploads,
                   download, mode, heardEarly>>

Next ==
    \/ Request \/ Accept \/ Take \/ Read \/ Eager
    \/ \E k \in Kinds : Send(k)

Spec == Init /\ [][Next]_vars

\* The answers waiting to go down never pass the AmQ.
WithinAmq == Answers(queue) <= Amq

\* The PLC hears no job before setup communication settled.
SetupBeforeJobs == ~heardEarly

\* At most one job of the server's own is outstanding at the client: the
\* AmQ called is at least one.
OneOwnJob == outstanding <= 1

\* A download outstanding is one the server is pulling or ending.
DownloadTracked == (download = "idle") <=> (outstanding = 0)

\* At most one upload runs.
OneUploadAtATime == uploads <= 1

\* Nothing is read before the connection is confirmed.
NothingBeforeConfirm == cotp /= "open" => queue \in {<<>>, <<"ctl">>}
=============================================================================
