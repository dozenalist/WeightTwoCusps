# Run from the package root. Windows Lean callers can pipe the six decimal
# lines here whether PARI is a native executable or installed under WSL.
$ErrorActionPreference = 'Stop'
$OutputEncoding = New-Object System.Text.UTF8Encoding($false)
[Console]::OutputEncoding = $OutputEncoding
$fields = @(([Console]::In.ReadToEnd() -replace '(\r?\n)\z','') -split '\r?\n')
if ($fields.Count -ne 6 -or @($fields | Where-Object { $_ -notmatch '^[0-9]+$' }).Count -ne 0) {
    throw 'Expected six nonnegative decimal integers, one per line.'
}
$scriptPath = 'Eisenstein/scripts/cusp_basis/request.gp'
$native = $null
# A missing application triggers PowerShell module discovery. Check PATH directly
# so the usual WSL installation can start GP without paying that cost each time.
foreach ($directory in ($env:PATH -split ';')) {
    if ($directory) {
        $candidate = [IO.Path]::Combine($directory.Trim('"'), 'gp.exe')
        if ([IO.File]::Exists($candidate)) { $native = $candidate; break }
    }
}
if ($native) {
    $env:CUSP_BASIS_REQUEST = $fields -join ','
    & $native -fq -s 256M $scriptPath
} else {
    $wsl = Get-Command wsl.exe -CommandType Application -ErrorAction Stop | Select-Object -First 1
    $wslArguments = @()
    if ($env:CUSP_BASIS_WSL_DISTRO) { $wslArguments += @('--distribution', $env:CUSP_BASIS_WSL_DISTRO) }
    $wslArguments += @('--exec', 'env', ('CUSP_BASIS_REQUEST=' + ($fields -join ',')),
                      'gp', '-fq', '-s', '256M', $scriptPath)
    & $wsl.Source @wslArguments
}
exit $LASTEXITCODE
