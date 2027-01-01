# Scope

LOGIN follows the username and password prompts used by Dovecot. There
is no standards-track LOGIN grammar. The transport must permit disclosure
before starting any mechanism. The account service prepares PLAIN strings,
checks passwords and authorizes the requested identity (4616 section 2).
SCRAM uses the ASCII option in 5802 section 2.2.

Left out of the rules are RFC 4422 sections 3.7, 4 and 5 duties for security
layers and authors of new protocols or mechanisms. None of these mechanisms
installs a layer. RFC 5802 sections 5.2, 6 and 8 requirements on SHA-1,
tls-unique, PLUS and GSS-API and RFC 7677 sections 4 and 5 on PLUS session
resumption and registrations are outside the non-PLUS SHA-256 SASL profile.
No channel binding is negotiated. Reject the p flag.
