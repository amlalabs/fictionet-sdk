# The domain names' proofs

The rules are in `rfc/domain-names`. `conforms_rfc` in `DomainNameRfc.lean` says
that the crate follows all of them it is responsible for, on every input:
syntax, wire encoding, names in certificates, SNI and URIs.

Not covered, since the crate does not do it: DNS name compression, keeping the
case of stored names, the step from Unicode names to ASCII, and comparing URI
names whose percent signs are written differently.

`lake build protoDomainNames`, from the root of the repository, checks them.
